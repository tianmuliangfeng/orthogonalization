"""Frozen training and resume routines used by the pilot Muon trajectories."""
import json
import os
from pathlib import Path
import sys
import time
from unittest.mock import patch

os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
from online import HERE, OnlineUpdate, core, matched_kernels, torch
from io_utils import PackedData, digest_json, evaluate_panels, read, sha, write_json

ROOT = HERE.parents[3]
os.chdir(ROOT)
sys.path.insert(0, str(ROOT / "code/commands/newton_muon_low_rank"))
# Multi-method analysis is outside the frozen Muon task.

CFG = read("code/config/newton_muon_low_rank/11_online192.json")
OUT = Path(CFG["output"])
DATA = Path(CFG["data"])


def build_engine(seed, method, data, device="cuda"):
    base = read(CFG["base"])
    base.update(seed=seed, steps=CFG["steps"], schedule_steps=CFG["steps"],
                warmdown_steps=CFG["warmdown_steps"], deterministic_algorithms=True)
    engine = core.Engine(base, "muon" if method == "muon" else "newton_full", data, device=device)
    online = OnlineUpdate(engine, CFG) if method == "online_low_rank" else None
    return engine, online


def store_pt(path, value):
    temp = path.with_suffix(".partial")
    torch.save(value, temp)
    os.replace(temp, path)


def mean_ce(row):
    parts = row["panels"].values()
    return sum(part["tokens"] * part["mean"] for part in parts) / sum(part["tokens"] for part in parts)


def run_job(seed, method, data, dev, contract):
    folder = OUT / f"seed_{seed}" / method
    folder.mkdir(exist_ok=True, parents=True)
    checkpoint = folder / "latest.pt"
    summary = folder / "summary.json"
    if summary.exists():
        result = read(summary)
        if result["contract"] != contract or sha(checkpoint) != result["checkpoint_sha256"]:
            raise ValueError("completed endpoint mismatch")
        return result

    if not (folder/"start.json").exists():
        write_json(folder/"start.json", {"time":time.time()})
    e, online = build_engine(seed, method, data)
    history, validations, overhead = [], [], {"checkpoint_seconds": 0.0}
    if checkpoint.exists():
        saved = torch.load(checkpoint, map_location="cpu", weights_only=False)
        if (saved["contract"], saved["seed"], saved["method"]) != (contract, seed, method):
            raise ValueError("checkpoint belongs to another trial")
        e.restore(saved["engine"])
        if online:
            online.restore(saved["online"])
        history, validations, overhead = saved["history"], saved["validation"], saved["overhead"]
        del saved
    else:
        validations.append(evaluate_panels(e, dev))
    timing = {}
    def optimizer_start(opt, args, kwargs):
        e.sync()
        timing["start"] = time.perf_counter()
    e.adam.register_step_pre_hook(optimizer_start)
    def optimizer_end(opt, args, kwargs):
        e.sync()
        timing["optimizers"] = time.perf_counter() - timing["start"]
    e.opt.register_step_post_hook(optimizer_end)
    original_correction = core.corrected_direction
    def timed_correction(*args):
        e.sync()
        start = time.perf_counter()
        direction = original_correction(*args)
        e.sync()
        timing["apply"] += time.perf_counter() - start
        return direction

    torch.cuda.reset_peak_memory_stats()
    with patch.object(core, "corrected_direction", timed_correction):
        while e.step < CFG["steps"]:
            version = online.version if online else None
            timing["apply"] = 0.
            row = e.update()
            row["forward_backward_and_checks_seconds"] = row["step_seconds"] - timing["optimizers"]
            row["raw_ema_seconds"] = online.times["raw_ema"] if online else 0.
            row["correction_seconds"] = timing["apply"]
            row["base_update_and_K_seconds"] = timing["optimizers"]-row["raw_ema_seconds"]-timing["apply"]
            row["factor_version_used"] = version
            row["factor_build_seconds"] = online.refresh() if online else 0.
            row["algorithm_seconds"] = row["step_seconds"] + row["factor_build_seconds"]
            history.append(row)
            if e.step in CFG["evaluation_steps"]:
                validations.append(evaluate_panels(e, dev))
            if e.step % CFG["checkpoint_interval"] == 0:
                saved_at = time.perf_counter()
                store_pt(checkpoint, dict(contract=contract, seed=seed, method=method,
                         engine=e.snapshot(), online=online.snapshot() if online else None,
                         history=history, validation=validations, overhead=overhead))
                overhead["checkpoint_seconds"] += time.perf_counter()-saved_at
            if e.step % 4 == 0 or e.step == 1:
                record = dict(state="TRAINING", seed=seed, method=method, step=e.step, total=CFG["steps"])
                write_json(OUT / "status.json", record)
                write_json(folder / "history.json", history)
                write_json(folder / "validation.json", validations)
                print(json.dumps(record), flush=True)
    result = dict(seed=seed, method=method, contract=contract, step=e.step, initial=e.initial_sha256,
                  elapsed_wall_seconds=time.time()-read(folder/"start.json")["time"],
                  final=core.parameter_digest(e.model), checkpoint_sha256=sha(checkpoint),
                  peak_reserved_bytes=torch.cuda.max_memory_reserved(),
                  algorithm_seconds=sum(v["algorithm_seconds"] for v in history),
                  validation_seconds=sum(v["seconds"] for v in validations),
                  factor_events=online.events if online else [], **overhead)
    write_json(summary, result)
    return result
