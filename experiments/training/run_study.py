"""Train or measure every registered cell in one study, optionally for a single seed."""
import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCRIPTS = ROOT / "code/scripts/muon_curvature_threshold"
PANELS = ROOT / "data/experiments/muon_curvature_threshold"
SEEDS = (20261121, 20261122, 20261123)
SMALL_GRID = ("0,0.00010416666666666667,0.00020833333333333335,0.0004166666666666667,"
              "0.0008333333333333334,.00125,.0025,.005,.01,.02,.04,.08")


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(script), *map(str, args)], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=["pilot", "long"])
    parser.add_argument("stage", choices=["train", "probe"])
    parser.add_argument("--seed", type=int, choices=SEEDS)
    parser.add_argument("--work", type=Path, default=ROOT / "work")
    args = parser.parse_args()
    root = args.work.resolve() / args.study
    model = root / "training"
    for seed in [args.seed] if args.seed else SEEDS:
        name = f"seed_{seed}"
        if args.stage == "train":
            trainer = ROOT / "pilot_train.py" if args.study == "pilot" else SCRIPTS / "long_train.py"
            run(trainer, "--seed", seed, "--out", model)
        elif args.study == "pilot":
            ckpt = model / name / "muon/latest.pt"
            panel = PANELS / "panels" / f"{name}.json"
            for folder, extra in [("runs", []), ("small-steps", ["--grid", SMALL_GRID])]:
                run(SCRIPTS / "probe.py", "--checkpoint", ckpt, "--panels", panel,
                    "--out", root / folder / name, *extra)
        else:
            for step in (192, 576, 768):
                label = f"step_{step:04d}"
                ckpt = model / name / (label + ".pt")
                for panel in ("panel_1", "panel_2"):
                    run(SCRIPTS / "long_probe.py", "--checkpoint", ckpt, "--seed", seed, "--step", step,
                        "--panel-id", panel, "--out", root / "runs" / name / label / panel)


if __name__ == "__main__":
    main()
