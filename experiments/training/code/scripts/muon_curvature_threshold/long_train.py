"""Train one registered 768-update Muon trajectory and retain its three frozen models."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[3]
CONFIG = Path("code/config/muon_curvature_threshold/long768_v1.json")
HISTORICAL = Path("data/experiments/newton_muon_low_rank/11_online_short/20261105_online192_01/contract.json")
STAGES = Path("code/scripts/newton_muon_low_rank")
STAGE_FILES = {
    "03_124m_pair": ["engine.py", "data.py", "reference.py", "temporal_math.py"],
    "04_low_rank_branch": ["core.py", "io_utils.py"],
    "05_bounded_strength": ["bounded.py"],
    "10_refresh_diagnosis": ["normalization_replay.py"],
    "11_online_short": ["online.py"],
}


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(4 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def atomic_json(path, obj):
    temp = path.with_suffix(".json.partial")
    temp.write_text(json.dumps(obj, indent=2, allow_nan=False) + "\n", encoding="utf8")
    os.replace(temp, path)


def ensure_json(path, obj):
    if path.exists():
        if read(path) != obj:
            raise ValueError(f"Inconsistent existing registration at {path}")
    else:
        atomic_json(path, obj)


def atomic_pt(torch, path, obj):
    partial = path.with_suffix(".pt.partial")
    torch.save(obj, partial)
    os.replace(partial, path)


def original_runtime():
    sys.path.insert(0, str(ROOT / STAGES / "11_online_short"))
    import online
    from data import PackedData
    return online, PackedData


def build_config(train, seed):
    template = read(ROOT / train["model_template"])
    expected_model = dict(train["model"], sequence_length=train["sequence_length"])
    if template["model"] != expected_model:
        raise ValueError("Model template does not match registered architecture")
    template.update(seed=seed, steps=train["steps"], schedule_steps=train["schedule_steps"],
                    warmdown_steps=train["warmdown_steps"], adam_lr=train["adam_peak_lr"],
                    microbatch=train["microbatch_sequences"], global_batch=train["global_batch_sequences"],
                    deterministic_algorithms=train["deterministic_algorithms"])
    template["newton"].update(lr=train["matrix_peak_lr"], momentum=train["matrix_momentum"],
                             ns_steps=train["newton_schulz_iterations"])
    return template


def check_inputs(train, sources):
    expected = read(ROOT / HISTORICAL)["sources"]
    current = {p.as_posix(): sha(ROOT / p) for p in sources}
    if any(value != expected[key] for key, value in current.items()):
        raise ValueError("Original training code or model template changed")
    root = ROOT / train["training_data"]
    manifest = read(root / "manifest.json")
    tokens = train["global_batch_sequences"] * train["sequence_length"] * train["steps"]
    spec = manifest["files"]["train"]
    if not (tokens == train["tokens_per_seed"] == spec["tokens"] - 1 and
            train["training_stream_sha256"] == spec["sha256"] and
            train["global_batch_sequences"] == train["microbatch_sequences"] * train["gradient_accumulation_steps"]):
        raise ValueError("Inconsistent token stream or batch configuration")
    for part in manifest["files"].values():
        path = root / part["name"]
        if path.stat().st_size != 2 * part["tokens"] or sha(path) != part["sha256"]:
            raise ValueError(f"Token stream changed: {path}")
    if sha(root / "documents.jsonl") != manifest["documents_sha256"]:
        raise ValueError("Training document index changed")
    return current


def environment(torch, train):
    if torch.cuda.device_count() != 1:
        raise RuntimeError("Expected exactly one visible A100")
    props = torch.cuda.get_device_properties(0)
    if (props.name, str(torch.__version__), str(torch.version.cuda)) != (
            train["accelerator"], train["pytorch_version"], train["cuda_runtime"]):
        raise RuntimeError(f"Unexpected training environment: {props.name}, {torch.__version__}, {torch.version.cuda}")
    return {"gpu": props.name,
            "torch": str(torch.__version__), "cuda": str(torch.version.cuda),
            "python": sys.version.split()[0], "cublas_workspace_config": os.environ["CUBLAS_WORKSPACE_CONFIG"]}


def freeze(torch, folder, meta, engine_state):
    step = engine_state["step"]
    target = folder / f"step_{step:04d}.pt"
    record = target.with_suffix(".json")
    if not target.exists():
        if record.exists():
            raise ValueError(f"Missing registered model {target}")
        frozen = {k: engine_state[k] for k in ("model", "step", "initial_sha256")}
        atomic_pt(torch, target, dict(meta, step=step, engine=frozen))
    elif not record.exists():
        # An interrupted previous publication may have committed the PT but not its receipt.
        saved = torch.load(target, weights_only=False, map_location="cpu", mmap=True)
        if (any(saved[k] != v for k, v in meta.items()) or saved["step"] != step or
                saved["engine"]["initial_sha256"] != engine_state["initial_sha256"] or
                saved["engine"]["model"].keys() != engine_state["model"].keys() or
                any(not torch.equal(v, saved["engine"]["model"][k]) for k, v in engine_state["model"].items())):
            raise ValueError(f"Orphan snapshot does not match resumed state at step {step}")
    receipt = dict(meta, step=step, tokens=meta["tokens_per_step"] * step,
                   initial_sha256=engine_state["initial_sha256"], checkpoint_sha256=sha(target))
    ensure_json(record, receipt)
    return receipt


def run(online, engine, train, folder, meta):
    torch = online.torch
    latest = folder / "latest.pt"
    stages = train["checkpoint_steps"]
    history = []
    if latest.is_file():
        saved = torch.load(latest, weights_only=False, map_location="cpu", mmap=True)
        if any(saved[k] != v for k, v in meta.items()):
            raise ValueError("Continuation checkpoint identity mismatch")
        engine.restore(saved["engine"])
        history = saved["history"]
        if len(history) != engine.step or not 0 <= engine.step <= train["steps"]:
            raise ValueError("Invalid continuation history")
        if engine.step in stages:
            freeze(torch, folder, meta, saved["engine"])
        del saved
    for step in stages:
        if step < engine.step:
            snap = folder / f"step_{step:04d}.pt"
            receipt = read(snap.with_suffix(".json"))
            if (receipt["step"] != step or receipt["checkpoint_sha256"] != sha(snap) or
                    any(receipt[k] != v for k, v in meta.items())):
                raise ValueError(f"Earlier registered snapshot mismatch: {snap}")
    with online.matched_kernels():
        while engine.step < train["steps"]:
            row = engine.update()
            step = engine.step
            lr_factor = min(1., (train["schedule_steps"] - step + 1) / train["warmdown_steps"])
            if row["tokens"] != step * meta["tokens_per_step"] or row["lr_multiplier"] != lr_factor:
                raise ValueError("Training trajectory departed from the registered token/LR schedule")
            history.append(row)
            if step % 32 == 0 or step in stages:
                state = engine.snapshot()
                atomic_pt(torch, latest, dict(meta, engine=state, history=history))
                if step in stages:
                    receipt = freeze(torch, folder, meta, state)
                    print(json.dumps(dict(event="frozen", **receipt)), flush=True)
                del state
                atomic_json(folder / "history.json", history)
            if step == 1 or step % 4 == 0:
                status = dict(event="training", seed=meta["seed"], step=step, total=train["steps"],
                              train_loss=row["train_loss"], tokens=row["tokens"])
                atomic_json(folder / "status.json", status)
                print(json.dumps(status), flush=True)
    atomic_json(folder / "history.json", history)
    summary = dict(meta, step=engine.step, tokens=history[-1]["tokens"], initial_sha256=engine.initial_sha256,
                   final_parameter_sha256=online.core.parameter_digest(engine.model),
                   training_seconds=engine.training_seconds,
                   snapshots={str(s): read(folder / f"step_{s:04d}.json")["checkpoint_sha256"] for s in stages})
    ensure_json(folder / "training-summary.json", summary)
    atomic_json(folder / "status.json", dict(event="complete", seed=meta["seed"], step=engine.step))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--out", type=Path, default=Path("training"))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--list-inputs", action="store_true")
    group.add_argument("--preflight-only", action="store_true")
    group.add_argument("--preflight-imports", action="store_true")
    args = parser.parse_args()
    os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
    if os.environ["CUBLAS_WORKSPACE_CONFIG"] != ":4096:8":
        raise ValueError("Expected CUBLAS_WORKSPACE_CONFIG=:4096:8")
    train = read(ROOT / CONFIG)["training"]
    original = [STAGES / stage / f for stage, names in STAGE_FILES.items() for f in names]
    original.append(Path(train["model_template"]))
    if args.list_inputs:
        paths = [*original, CONFIG, HISTORICAL, Path(__file__).resolve().relative_to(ROOT)]
        paths.extend(Path(train["training_data"]) / f for f in ("manifest.json", "documents.jsonl", "train.bin", "probe_discovery.bin"))
        print("\n".join(p.as_posix() for p in paths))
        return
    source_hashes = check_inputs(train, original)
    source_hashes[Path(__file__).resolve().relative_to(ROOT).as_posix()] = sha(Path(__file__))
    if args.preflight_only:
        print("Verified historical sources, complete training stream and registered training settings")
        return
    online, packed_data = original_runtime()
    if args.preflight_imports:
        cfg = build_config(train, train["seeds"][0])
        packed_data(ROOT / train["training_data"], cfg["model"]["sequence_length"], cfg["validation_tokens"])
        print("Imported matched engine and verified split, token range and index coverage", flush=True)
        return
    if args.seed not in train["seeds"]:
        parser.error("--seed must name a registered training initialization")
    import fcntl
    folder = args.out / f"seed_{args.seed}"
    folder.mkdir(parents=True, exist_ok=True)
    # This single-card experiment intentionally uses a single process at a time.
    with (args.out / "training.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        env = environment(online.torch, train)
        cfg = build_config(train, args.seed)
        data = packed_data(ROOT / train["training_data"], cfg["model"]["sequence_length"], cfg["validation_tokens"])
        design_sha = sha(ROOT / CONFIG)
        shared = dict(design_sha256=design_sha, sources=source_hashes, environment=env, data=data.identity)
        ensure_json(args.out / "training-contract.json", shared)
        digest = hashlib.sha256(json.dumps(shared, sort_keys=True).encode()).hexdigest()
        meta = dict(contract=digest, design_sha256=design_sha, seed=args.seed, method=train["method"],
                    tokens_per_step=train["tokens_per_update"])
        engine = online.core.Engine(cfg, train["method"], data)
        ensure_json(folder / "initialization.json", dict(meta, initial_sha256=engine.initial_sha256))
        run(online, engine, train, folder, meta)


if __name__ == "__main__":
    main()
