"""Train one independent 192-update Muon pilot with the registered schedule."""
import argparse
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SEEDS = (20261121, 20261122, 20261123)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, required=True, choices=SEEDS)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
    sys.path.insert(0, str(ROOT / "code/scripts/newton_muon_low_rank/11_online_short"))
    import run as original
    cfg = original.CFG
    base = original.read(cfg["base"])
    torch = original.torch
    if torch.cuda.device_count() != 1:
        raise RuntimeError("Select one visible CUDA device")
    data = original.PackedData(ROOT / cfg["data"], base["model"]["sequence_length"], base["validation_tokens"])
    dev = original.read(cfg["development"])
    if len(data.tokens["train"]) != cfg["steps"] * base["global_batch"] * data.sequence + 1 or sum(map(len, dev.values())) != 128:
        raise ValueError("Unexpected training prefix or development panels")
    original.OUT = out
    out.mkdir(parents=True, exist_ok=True)
    import fcntl
    with (out / "training.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        signature = dict(seed=args.seed, config=cfg, model=base, data=data.identity, development=original.digest_json(dev),
                         torch=str(torch.__version__), cuda=torch.version.cuda, gpu=torch.cuda.get_device_name(0))
        with original.matched_kernels():
            original.run_job(args.seed, "muon", data, dev, original.digest_json(signature))


if __name__ == "__main__":
    main()
