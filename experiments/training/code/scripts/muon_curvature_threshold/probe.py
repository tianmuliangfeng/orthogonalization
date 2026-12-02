"""Frozen 124M single-matrix loss probes. Run from a checkout with the pinned reference model."""
import argparse
import hashlib
import json
import math
import os
import sys
import time
from pathlib import Path
from statistics import fmean

os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")

import torch
import torch.nn.functional as F

REFERENCE = Path(__file__).resolve().parents[1] / "newton_muon_low_rank" / "03_124m_pair"
sys.path.insert(0, str(REFERENCE))
from reference import LlamaForCausalLM, ModelConfig


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(8 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, allow_nan=False).encode()).hexdigest()


def save(path, value):
    tmp = path.with_suffix(".partial")
    tmp.write_text(json.dumps(value, allow_nan=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def synthetic():
    generator = torch.Generator().manual_seed(2012)
    panels = {}
    for key in ("gradient", "calibration", "test"):
        panels[key] = [
            {"doc_id": f"{key}{i}", "tokens": torch.randint(127, (33,), generator=generator).tolist()}
            for i in range(6)
        ]
    return {"sequence_length": 32, "seed": 2012, "panels": panels}


def load_data(panel, config, device):
    length = panel["sequence_length"]
    if not 1 <= length <= config.sequence_length:
        raise ValueError("panel has invalid sequence length")
    ids, tokens, seen = {}, {}, set()
    for key, role in zip(("A", "B", "C"), ("gradient", "calibration", "test")):
        records = panel["panels"][role]
        ids[key] = [record["doc_id"] for record in records]
        for doc in ids[key]:
            if doc in seen:
                raise ValueError(f"panel document duplicated: {doc}")
            seen.add(doc)
        batch = torch.tensor([record["tokens"] for record in records], dtype=torch.long)
        if batch.ndim != 2 or batch.shape[1] != length + 1 or not 0 <= batch.min() <= batch.max() < config.vocab_size:
            raise ValueError(f"invalid token windows in {role}")
        tokens[key] = batch.to(device)
    return ids, tokens


def layer_forward(model, block, hidden):
    length = hidden.size(1)
    return block(hidden, model.rope_cos[:length][None, :, None, :],
                 model.rope_sin[:length][None, :, None, :],
                 False, model.xtx_tmp_d, model.xtx_tmp_ff)


def losses(model, hidden, layer, targets):
    for block in model.layers[layer:]:
        hidden = layer_forward(model, block, hidden)
    logits = model.lm_head(model.norm(hidden))
    per_token = F.cross_entropy(logits.flatten(0, 1), targets.flatten(), reduction="none")
    return per_token.reshape_as(targets).double().mean(1)


def gradients(model, tokens, selected, micro):
    model.zero_grad(set_to_none=True)
    for windows in tokens.split(micro):
        hidden = model.tok_embeddings(windows[:, :-1])
        per_doc = losses(model, hidden, 0, windows[:, 1:])
        (per_doc.sum() / len(tokens)).backward()
    result = {name: p.grad.detach().clone() for name, p in selected.items()}
    model.zero_grad(set_to_none=True)
    return result


@torch.no_grad()
def prefix(model, tokens, depth, micro):
    batches = []
    for windows in tokens.split(micro):
        hidden = model.tok_embeddings(windows[:, :-1])
        for block in model.layers[:depth]:
            hidden = layer_forward(model, block, hidden)
        batches.append((hidden, windows[:, 1:]))
    return batches


@torch.no_grad()
def evaluate(model, batches, depth):
    return torch.cat([losses(model, hidden, depth, y) for hidden, y in batches]).cpu().tolist()


@torch.no_grad()
def directions(gradient):
    # Roundoff in FP32 gradient construction can create tiny singular values.
    # Record both numerical ranks; the empirical polar uses the full thin SVD.
    g = gradient.double()
    u, s, vt = torch.linalg.svd(g, full_matrices=False)
    if s[0] <= 0 or not torch.isfinite(s).all():
        raise ValueError("gradient SVD is degenerate or nonfinite")
    split = len(s) // 2
    means = [s[:split].mean(), s[split:].mean()]
    blocks = torch.cat([means[0].expand(split), means[1].expand(len(s) - split)])
    raw = {"polar": u @ vt, "gradient": g, "two_block": (u * blocks) @ vt}
    scaled = {name: (d * (math.sqrt(len(s)) / d.norm())).float() for name, d in raw.items()}
    diagnostics = {
        "n": len(s), "split": split, "singular_values": s.tolist(),
        "rank_fp32": int((s > s[0] * max(g.shape) * torch.finfo(torch.float32).eps).sum()),
        "rank_fp64": int((s > s[0] * max(g.shape) * torch.finfo(torch.float64).eps).sum()),
        "dispersion": float(math.sqrt(len(s)) * s.norm() / s.sum()),
        "block_means": [float(x) for x in means],
        "direction_norms": {name: float(d.double().norm()) for name, d in scaled.items()},
        "gradient_alignment": {name: float((g * d).sum()) for name, d in scaled.items()},
    }
    return scaled, vt, diagnostics


@torch.no_grad()
def activations(model, batches, depth, vt):
    gram = torch.zeros_like(vt)
    radii = []
    for hidden, _ in batches:
        x = model.layers[depth].attn_norm(hidden).flatten(0, 1).double()
        gram += x.T @ x
        radii.append(x.norm(dim=1))
    radius = torch.cat(radii)
    split = vt.shape[0] // 2
    top = vt[:split]
    eigenvalues = torch.linalg.eigvalsh(gram)
    return {
        "radius_mean": float(radius.mean()),
        "radius_cv": float(radius.std(unbiased=False) / radius.mean()),
        "radius_q50_q90_q99": torch.quantile(radius, radius.new_tensor([.5, .9, .99])).tolist(),
        "stable_rank": float(gram.trace() / eigenvalues[-1]),
        "top_half_angular_energy_fraction_weighted_by_radius_squared": float(((top @ gram) * top).sum() / gram.trace()),
    }


def rotate(direction, rotation_seed):
    generator = torch.Generator(device="cpu").manual_seed(rotation_seed)
    rows = direction.shape[0]
    perm = torch.randperm(rows, generator=generator).to(direction.device)
    signs = (2 * torch.randint(2, (rows,), generator=generator) - 1).to(direction)
    return signs[:, None] * direction[perm]


@torch.no_grad()
def inspect_layer(model, depth, matrix, parameter, gradients_a, gradients_c, cache, docs, args, identity):
    started = time.monotonic()
    original = parameter.clone()
    base = {key: evaluate(model, cache[key], depth) for key in ("B", "C")}
    ds, vt, diagnostic = directions(gradients_a[matrix])
    diagnostic["activation_A"] = activations(model, cache["A"], depth, vt)
    rotated = {f"perm{i+1}": rotate(ds["polar"], seed) for i, seed in enumerate(args.rotations)}
    # Reuse exact duplicates, e.g. the selected polar update in the radial sweep.
    measured = {}

    def measure(panel, name, t):
        if t == 0:
            return base[panel]
        key = (panel, name, t)
        if key not in measured:
            direction = ds[name] if name in ds else rotated[name]
            try:
                parameter.copy_(original + t * direction)
                measured[key] = evaluate(model, cache[panel], depth)
            finally:
                parameter.copy_(original)
        return measured[key]

    selection, evaluated = {}, {}
    for name, direction in ds.items():
        curve = {str(t): measure("B", name, -t) for t in args.grid}
        chosen = min(args.grid, key=lambda t: (fmean(curve[str(t)]), t))
        selection[name] = {"t": chosen, "losses": curve}
        h = args.curvature_step
        slope = float((gradients_c[matrix].double() * direction.double()).sum())
        curvature = (fmean(measure("B", name, h)) + fmean(measure("B", name, -h)) - 2 * fmean(base["B"])) / h**2
        evaluated[name] = {
            "t": chosen, "loss": measure("C", name, -chosen),
            "linear_gain": chosen * slope, "quadratic_gain": chosen * slope - chosen**2 * curvature / 2,
            "calibration_curvature": curvature, "curvature_step": h,
            "calibration_plus": measure("B", name, h), "calibration_minus": measure("B", name, -h),
            "test_directional_inner_product": slope,
        }
    radial = []
    for name in ("polar", *rotated):
        for t in args.radial_steps:
            radial.append({"direction": "polar", "rotation": "identity" if name == "polar" else name,
                           "t": t, "plus": measure("C", name, t), "minus": measure("C", name, -t)})
    if not torch.equal(parameter, original):
        raise RuntimeError("probe failed to restore original weights")
    copies = {key: evaluate(model, cache[key], depth) for key in base}
    restore = max(abs(old - new) for key in base for old, new in zip(base[key], copies[key]))
    if restore > 1e-6:
        raise RuntimeError(f"restored document loss drift {restore}")
    return {"schema": 1, "identity": identity, "seed": args.seed, "matrix": matrix, "docs": docs,
            "base": base, "grid": args.grid, "diagnostics": diagnostic, "selection": selection,
            "evaluated": evaluated, "radial": radial, "restoration_max_ce_error": restore,
            "seconds": time.monotonic() - started}


def positive_list(s):
    values = [float(v) for v in s.split(",")]
    if values != sorted(set(values)) or not all(math.isfinite(v) and v >= 0 for v in values):
        raise argparse.ArgumentTypeError("expected increasing nonnegative values")
    return values


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument("--panels", type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--device", default="cuda")
    p.add_argument("--smoke", action="store_true")
    p.add_argument("--layers", default="0,5,11")
    p.add_argument("--families", default="k,v")
    p.add_argument("--grid", type=positive_list, default=positive_list("0,.00125,.0025,.005,.01,.02,.04,.08"))
    p.add_argument("--radial-steps", type=positive_list, default=positive_list(".0025,.01,.04"))
    p.add_argument("--curvature-step", type=float, default=.0025)
    p.add_argument("--rotations", default="104729,130363")
    p.add_argument("--microbatch", type=int, default=2)
    args = p.parse_args()
    if (args.grid[0] != 0 or args.radial_steps[0] <= 0 or not 0 < args.curvature_step
            or not math.isfinite(args.curvature_step) or args.microbatch < 1):
        p.error("invalid probing scale or microbatch")
    args.rotations = [int(v) for v in args.rotations.split(",")]
    if len(set(args.rotations)) != len(args.rotations):
        p.error("rotation seeds must be distinct")
    if not args.smoke and (not args.panels or not args.checkpoint or args.device != "cuda"):
        p.error("formal probes require checkpoint, panels, and CUDA")
    torch.manual_seed(2012)
    torch.set_num_threads(2)
    torch.set_float32_matmul_precision("highest")
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    torch.use_deterministic_algorithms(True)
    if args.device == "cuda" and not args.smoke:
        if torch.cuda.device_count() != 1 or "A100" not in torch.cuda.get_device_name(0):
            raise RuntimeError("select exactly one authorized A100 via CUDA_VISIBLE_DEVICES")
    if args.smoke:
        config = ModelConfig(vocab_size=127, n_layer=2, n_head=2, n_embd=16, intermediate_size=32,
                             sequence_length=32)
        panel = synthetic()
        model = LlamaForCausalLM(config, "muon")
        layers = [0, 1] if args.layers == "0,5,11" else [int(x) for x in args.layers.split(",")]
        weight_id = "deterministic-random-smoke"
    else:
        layers = [int(x) for x in args.layers.split(",")]
        panel = read(args.panels)
        config = ModelConfig()
        model = LlamaForCausalLM(config, "muon")
        ckpt = torch.load(args.checkpoint, weights_only=False, map_location="cpu", mmap=True)
        if ckpt["engine"]["step"] != 192 or ckpt["seed"] != panel["seed"] or ckpt["method"] != "muon":
            raise ValueError("checkpoint metadata does not match the panel and expected training trajectory")
        model.load_state_dict(ckpt["engine"]["model"], strict=True)
        del ckpt
        weight_id = sha(args.checkpoint)
        summary = args.checkpoint.with_name("summary.json")
        if summary.exists() and read(summary)["checkpoint_sha256"] != weight_id:
            raise ValueError("checkpoint does not match the historical record")
    families = args.families.split(",")
    if not set(families) <= {"k", "v"} or any(not 0 <= i < config.n_layer for i in layers):
        p.error("invalid requested layer or matrix family")
    args.seed = panel["seed"]
    docs, tokens = load_data(panel, config, args.device)
    model = model.float().eval().to(args.device).requires_grad_(False)
    names = [f"layers.{i}.attn.{f}_proj.weight" for i in layers for f in families]
    out = args.out
    (out / "layers").mkdir(exist_ok=True, parents=True)
    contract = {"schema": 1, "seed": args.seed, "smoke": args.smoke, "torch": str(torch.__version__),
                "cuda": torch.version.cuda, "device": str(torch.cuda.get_device_name(0)) if args.device == "cuda" else "cpu",
                "checkpoint": weight_id, "panels": fingerprint(panel), "model": vars(config),
                "script_sha256": sha(Path(__file__)), "reference_sha256": sha(REFERENCE / "reference.py"),
                "grid": args.grid, "microbatch": args.microbatch, "radial_steps": args.radial_steps,
                "rotations": args.rotations, "curvature_step": args.curvature_step,
                "fp32_tf32_disabled": True}
    identity = fingerprint(contract)
    contract_path = out / "run.json"
    if contract_path.exists() and read(contract_path) != contract:
        raise ValueError("output belongs to a different protocol")
    save(contract_path, contract)
    pending = {}
    for name in names:
        path = out / "layers" / f"{name}.json"
        if path.exists():
            if read(path)["identity"] != identity:
                raise ValueError(f"stale result {path}")
        else:
            pending[name] = model.get_parameter(name).requires_grad_(True)
    if not pending:
        return
    gradients_a = gradients(model, tokens["A"], pending, args.microbatch)
    gradients_c = gradients(model, tokens["C"], pending, args.microbatch)
    model.requires_grad_(False)
    for depth in layers:
        subset = {k: v for k, v in pending.items() if k.startswith(f"layers.{depth}.")}
        if not subset:
            continue
        cache = {k: prefix(model, seq, depth, args.microbatch) for k, seq in tokens.items()}
        # Compare the cached-prefix scoring path against the original model's CE.
        with torch.no_grad():
            w = tokens["C"][:args.microbatch]
            _, ref = model(w[:, :-1], w[:, 1:].contiguous(), return_logits=False)
            cached = fmean(evaluate(model, cache["C"][:1], depth))
            if abs(float(ref) - cached) > 2e-5:
                raise RuntimeError(f"reference and probe losses disagree at depth {depth}")
        for name, param in subset.items():
            print(json.dumps({"event": "start", "matrix": name, "seed": args.seed}), flush=True)
            record = inspect_layer(model, depth, name, param, gradients_a, gradients_c, cache, docs, args, identity)
            save(out / "layers" / f"{name}.json", record)
            print(json.dumps({"event": "complete", "matrix": name, "seconds": record["seconds"]}), flush=True)
        del cache


if __name__ == "__main__":
    main()
