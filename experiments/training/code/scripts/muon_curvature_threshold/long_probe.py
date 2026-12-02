"""Measure one registered (training seed, step, common document panel) cell."""
import argparse
import json
import os
from contextlib import contextmanager
from pathlib import Path
from statistics import fmean

import probe
from probe import (LlamaForCausalLM, ModelConfig, evaluate, fingerprint, gradients,
                   inspect_layer, load_data, prefix, read, save, sha, torch)


ROOT = Path(__file__).resolve().parents[3]
DESIGN = ROOT / "code/config/muon_curvature_threshold/long768_v1.json"
DEFAULT_PANELS = ROOT / "data/experiments/muon_curvature_threshold/long768_v1/panels"


@contextmanager
def cell_lock(path):
    with path.open("a+b") as lock:
        if os.name == "nt":
            import msvcrt
            lock.seek(0)
            msvcrt.locking(lock.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def configure_cpu_or_gpu(smoke, training):
    torch.set_num_threads(2)
    torch.set_float32_matmul_precision("highest")
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    torch.use_deterministic_algorithms(True)
    if not smoke and (torch.cuda.device_count() != 1 or torch.cuda.get_device_name(0) != training["accelerator"]
                      or str(torch.__version__) != training["pytorch_version"]
                      or torch.version.cuda != training["cuda_runtime"]):
        raise ValueError("Long probes require the registered single-A100 environment")


def verified_panels(panel_dir, spec):
    audit_path = panel_dir / "audit.json"
    if sha(audit_path) != spec["audit_sha256"]:
        raise ValueError("Panel audit file differs from the design")
    audit = read(audit_path)
    if (audit["selected_exact_train_window_overlap"] != 0 or
            audit["panel_sha256"] != spec["panel_file_sha256"]):
        raise ValueError("Inconsistent panel provenance")
    panels, seen = {}, set()
    counts = spec["documents_per_panel"]
    for pid in spec["ids"]:
        path = panel_dir / f"{pid}.json"
        if sha(path) != spec["panel_file_sha256"][path.name]:
            raise ValueError(f"Incorrect panel bytes for {pid}")
        panel = read(path)
        if panel["panel_id"] != pid or panel["sequence_length"] != spec["predicted_tokens_per_document"]:
            raise ValueError("Common panel ID or sequence length changed")
        for role, size in (("gradient", counts["gradient"]), ("calibration", counts["calibration"]),
                           ("test", counts["evaluation"])):
            rows = panel["panels"][role]
            if len(rows) != size:
                raise ValueError(f"Wrong document count for {pid}/{role}")
            for row in rows:
                if row["doc_id"] in seen or len(row["tokens"]) != panel["sequence_length"] + 1:
                    raise ValueError("Duplicate document or invalid token window in common panels")
                seen.add(row["doc_id"])
        panels[pid] = panel
    return panels


def smoke_panels(panel_ids):
    # The locked files are checked separately. Tiny preflight text is wholly synthetic.
    result = {}
    for index, pid in enumerate(panel_ids):
        roles = {}
        for role_index, role in enumerate(("gradient", "calibration", "test")):
            rng = torch.Generator(device="cpu").manual_seed(451 + 10 * index + role_index)
            roles[role] = [
                {"doc_id": f"synthetic-{pid}-{role}-{i}",
                 "tokens": torch.randint(0, 127, (17,), generator=rng).tolist()}
                for i in range(4)
            ]
        result[pid] = {"panel_id": pid, "sequence_length": 16, "panels": roles}
    return result


def load_model(args, training):
    torch.manual_seed(args.seed)
    if args.smoke:
        cfg = ModelConfig(vocab_size=127, n_layer=2, n_head=2, n_embd=16,
                          intermediate_size=32, sequence_length=16)
        return LlamaForCausalLM(cfg, "muon"), cfg, f"smoke-{args.seed}", None
    cfg = ModelConfig(**training["model"], sequence_length=training["sequence_length"])
    receipt = read(args.checkpoint.with_suffix(".json"))
    digest = sha(args.checkpoint)
    expected = {"seed": args.seed, "method": "muon", "step": args.step, "design_sha256": sha(DESIGN)}
    if any(receipt.get(k) != v for k, v in expected.items()) or receipt["checkpoint_sha256"] != digest:
        raise ValueError("Snapshot receipt does not identify the requested training checkpoint")
    if receipt["tokens"] != args.step * training["tokens_per_update"]:
        raise ValueError("Snapshot training token count differs from design")
    ckpt = torch.load(args.checkpoint, weights_only=False, map_location="cpu", mmap=True)
    if (any(ckpt.get(k) != v for k, v in expected.items()) or ckpt["contract"] != receipt["contract"] or
            ckpt["engine"]["step"] != args.step or ckpt["engine"]["initial_sha256"] != receipt["initial_sha256"]):
        raise ValueError("Snapshot metadata does not match its receipt")
    model = LlamaForCausalLM(cfg, "muon")
    model.load_state_dict(ckpt["engine"]["model"], strict=True)
    return model, cfg, digest, receipt["contract"]


@torch.no_grad()
def check_prefix(model, windows, cached, depth):
    _, reference = model(windows[:, :-1], windows[:, 1:].contiguous(), return_logits=False)
    if abs(float(reference) - fmean(evaluate(model, cached[:1], depth))) > 2e-5:
        raise RuntimeError(f"Cached and reference losses disagree at depth {depth}")


@torch.no_grad()
def cross_scores(model, depth, param, grad_a, cache, other, cross_docs, record):
    # Reconstruct the already fitted directions under deterministic SVD, checking
    # replay on the original C exactly before scoring the same weights on other C.
    ds, _, _ = probe.directions(grad_a)
    original = param.detach().clone()
    baseline = evaluate(model, cache["X"], depth)
    result = {}
    for method, chosen in record["evaluated"].items():
        t = chosen["t"]
        try:
            if t:
                param.copy_(original + (-t) * ds[method])
            replay = evaluate(model, cache["C"], depth) if t else record["base"]["C"]
            if replay != chosen["loss"]:
                raise ValueError("Selected direction did not reproduce its diagonal C losses")
            loss = evaluate(model, cache["X"], depth) if t else baseline
            result[method] = {"t": t, "loss": loss}
        finally:
            param.copy_(original)
    restored = evaluate(model, cache["X"], depth)
    if not torch.equal(original, param) or restored != baseline:
        raise ValueError("Failed exact off-diagonal weight or baseline restoration")
    return {"panel_id": other, "docs": cross_docs, "base": baseline, "evaluated": result,
            "restoration_max_ce_error": 0.0}


def run(args, design):
    spec = design["probe"]
    training = design["training"]
    panel_spec = design["panels"]
    other = next(pid for pid in panel_spec["ids"] if pid != args.panel_id)
    cross = args.step == design["sensitivity_checks"]["crossed_evaluation_panels"]["step"]
    configure_cpu_or_gpu(args.smoke, training)
    panels = smoke_panels(panel_spec["ids"]) if args.smoke else verified_panels(args.panel_dir, panel_spec)
    device = "cpu" if args.smoke else "cuda"
    model, cfg, weight, train_contract = load_model(args, training)
    model = model.float().eval().to(device).requires_grad_(False)
    own = panels[args.panel_id]
    docs, tokens = load_data(own, cfg, device)
    if cross:
        other_docs, other_tokens = load_data(panels[other], cfg, device)
        tokens["X"] = other_tokens["C"]
    args.grid = spec["step_grid"]
    args.radial_steps = spec["radial_steps"]
    args.rotations = spec["rotation_seeds"]
    args.curvature_step = spec["curvature_step"]
    micro = spec["microbatch_sequences"]
    names = spec["matrix_names"] if not args.smoke else ["layers.0.attn.k_proj.weight", "layers.1.attn.v_proj.weight"]
    contract = {
        "schema": "long768_probe_v1", "seed": args.seed, "step": args.step, "panel_id": args.panel_id,
        "smoke": args.smoke, "checkpoint": weight, "training_contract": train_contract,
        "panels": fingerprint(own), "panel_sha256": panel_spec["panel_file_sha256"][args.panel_id + ".json"],
        "panel_files_sha256": panel_spec["panel_file_sha256"], "cross_panel_id": other if cross else None,
        "design_sha256": sha(DESIGN), "model": vars(cfg), "torch": str(torch.__version__),
        "cuda": torch.version.cuda, "device": device if args.smoke else torch.cuda.get_device_name(0),
        "script_sha256": sha(Path(__file__)), "measurement_sha256": sha(Path(probe.__file__)),
        "reference_sha256": sha(probe.REFERENCE / "reference.py"), "grid": args.grid, "microbatch": micro,
        "radial_steps": args.radial_steps, "rotations": args.rotations, "matrix_names": names,
        "curvature_step": args.curvature_step, "fp32_tf32_disabled": True,
    }
    out = args.out
    (out / "layers").mkdir(exist_ok=True, parents=True)
    identity = fingerprint(contract)
    run_path = out / "run.json"
    if run_path.is_file() and read(run_path) != contract:
        raise ValueError(f"Conflicting cell already exists at {out}")
    save(run_path, contract)
    paths = {k: out / "layers" / f"{k}.json" for k in names}
    pending = {}
    for name, path in paths.items():
        if path.exists():
            row = read(path)
            checksum = row.pop("record_sha256")
            if (row["identity"] != identity or row["matrix"] != name or
                    fingerprint(row) != checksum):
                raise ValueError(f"Corrupt or stale layer in {path}")
        else:
            pending[name] = model.get_parameter(name).requires_grad_(True)
    if pending:
        ga = gradients(model, tokens["A"], pending, micro)
        gc = gradients(model, tokens["C"], pending, micro)
        model.requires_grad_(False)
        for depth in sorted({int(name.split(".")[1]) for name in pending}):
            cache = {k: prefix(model, seq, depth, micro) for k, seq in tokens.items()}
            for k in ("C", "X") if cross else ("C",):
                check_prefix(model, tokens[k][:micro], cache[k], depth)
            for name, param in pending.items():
                if int(name.split(".")[1]) != depth:
                    continue
                print(json.dumps({"event": "measurement", "seed": args.seed, "step": args.step,
                                  "panel_id": args.panel_id, "matrix": name}), flush=True)
                row = inspect_layer(model, depth, name, param, ga, gc, cache, docs, args, identity)
                row.update({"step": args.step, "panel_id": args.panel_id})
                if cross:
                    row["cross"] = cross_scores(model, depth, param, ga[name], cache, other, other_docs["C"], row)
                row["record_sha256"] = fingerprint(row)
                save(paths[name], row)
            del cache
    receipt = {"schema": "long768_cell_receipt_v1", "identity": identity,
               "seed": args.seed, "step": args.step, "panel_id": args.panel_id,
               "layer_file_sha256": {name: sha(path) for name, path in paths.items()}}
    receipt_path = out / "receipt.json"
    if receipt_path.is_file() and receipt != read(receipt_path):
        raise ValueError("Layer files disagree with completed cell receipt")
    save(receipt_path, receipt)
    print(json.dumps({"event": "cell_complete", "seed": args.seed, "step": args.step,
                      "panel_id": args.panel_id, "matrices": len(names), "cross": cross}), flush=True)


def main():
    design = read(DESIGN)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path)
    parser.add_argument("--seed", type=int, required=True, choices=design["training"]["seeds"])
    parser.add_argument("--step", type=int, required=True, choices=design["training"]["checkpoint_steps"])
    parser.add_argument("--panel-id", required=True, choices=design["panels"]["ids"])
    parser.add_argument("--panel-dir", type=Path, default=DEFAULT_PANELS)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--smoke", action="store_true", help="Tiny CPU fixture, indexed by the registered panel IDs")
    args = parser.parse_args()
    if not args.smoke and args.checkpoint is None:
        parser.error("--checkpoint is required in production")
    args.out.mkdir(parents=True, exist_ok=True)
    with cell_lock(args.out / "cell.lock"):
        run(args, design)


if __name__ == "__main__":
    main()
