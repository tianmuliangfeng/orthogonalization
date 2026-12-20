"""Recompute the step-768 paired intervals and post hoc amplitude checks.

Run beside analyze_main.py and endpoint_diagnostics.py, or pass their directory
as --empirical-dir. All results use recorded losses. No steps are refitted.
"""
import argparse
import sys
from collections import defaultdict
from pathlib import Path
from statistics import fmean

import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--empirical-dir", type=Path, default=Path(__file__).resolve().parent)
    sys.path.insert(0, str(parser.parse_args().empirical_dir.resolve()))
    from analyze_main import CONFIG, DATA, PairedBootstrap, doc_ids, gains, read
    from analyze_pilot import METHODS, radial_costs, require
    from endpoint_diagnostics import read_records

    cfg = read(CONFIG)
    panels = read(DATA / "document-panels.json")
    ids = cfg["panels"]["ids"]
    n = cfg["panels"]["documents_per_panel"]["evaluation"]
    boot = PairedBootstrap(ids, n, cfg["analysis"]["bootstrap"])
    target = cfg["analysis"]["co_primary_estimands"]["R"]["radial_step"]
    steps = cfg["probe"]["radial_steps"]
    by_panel = {p: [] for p in ids}
    groups = defaultdict(list)
    calibration, crossed, costs = [], [], []
    polar_larger, half_step = 0, 0

    for row in read_records(DATA / "runs"):
        pid = row["panel_id"]
        fit, cross = row["evaluated"], row["cross"]
        require(row["docs"]["C"] == doc_ids(panels[pid])["C"], "Wrong evaluation order")
        require(cross["panel_id"] != pid and cross["docs"] == doc_ids(panels[cross["panel_id"]])["C"],
                "Wrong crossed panel")
        require(all(fit[k]["t"] == cross["evaluated"][k]["t"] for k in METHODS), "Steps changed")
        g = gains(row["base"]["C"], fit, n)
        other = gains(cross["base"], cross["evaluated"], n)
        calibration.append([fmean(row["base"]["B"]) - fmean(row["selection"][k]["losses"][str(fit[k]["t"])])
                            for k in METHODS])
        crossed.append([other[k + "_over_zero"].mean() for k in METHODS])

        p, b = fit["polar"]["t"], fit["two_block"]["t"]
        group = "unequal" if p != b else ("both zero" if p == 0 else "equal positive")
        groups[group].append([g["G"].mean(), other["G"].mean()])
        polar_larger += p > steps[0]
        half_step += p > 0 and b == p / 2

        # Only the identity polar direction has held-out losses on this fixed grid.
        minus = {e["t"]: e["minus"] for e in row["radial"] if e["rotation"] == "identity"}
        require(set(minus) == set(steps), "Incomplete polar sweep")
        if p in minus:
            require(minus[p] == fit["polar"]["loss"], "Selected and fixed polar losses disagree")
        fixed = {t: np.subtract(row["base"]["C"], minus[t]) for t in steps}
        pairs = [(identity, rotated) for _, t, _, identity, rotated in radial_costs(row) if t == target]
        require(len(pairs) == 2, "Expected two permutations")
        original, rotated = np.mean(pairs, axis=0)
        costs.append([original.mean(), rotated.mean()])
        # The two prespecified endpoints come first. The others use pointwise intervals.
        contrasts = {
            "Polar loss minus two-block loss": g["G"],
            "Rotated minus original even cost": rotated - original,
            "Polar gain over zero": g["polar_over_zero"],
            "Two-block gain over zero": g["two_block_over_zero"],
            "Raw-gradient gain over zero": g["gradient_over_zero"],
            "Raw-gradient loss minus two-block loss": g["two_block_over_gradient"],
            "Polar loss minus raw-gradient loss": g["gradient_over_zero"] - g["polar_over_zero"],
            **{f"Fixed polar gain over zero at t={t}": fixed[t] for t in steps},
            f"Polar gain at {steps[0]} minus gain at {steps[1]}": fixed[steps[0]] - fixed[steps[1]],
            f"Polar gain at {steps[0]} minus selected polar gain": fixed[steps[0]] - g["polar_over_zero"],
        }
        by_panel[pid].append(np.column_stack(list(contrasts.values())))

    # Average over seeds and matrices before resampling the shared documents.
    require(all(len(v) == 18 for v in by_panel.values()), "Expected 18 fits per panel")
    values = {pid: np.mean(v, axis=0) for pid, v in by_panel.items()}
    joint = boot.summarize({p: v[:, :2] for p, v in values.items()}, simultaneous=True)
    ordinary = boot.summarize({p: v[:, 2:] for p, v in values.items()})
    print("Step 768, micro-nats per token, 95% paired document intervals for fixed fits")
    for i, (label, iv) in enumerate(zip(contrasts, joint + ordinary, strict=True)):
        prefix, kind = ("simul_", "joint") if i < 2 else ("", "ordinary")
        lo, hi = iv[prefix + "lo95"], iv[prefix + "hi95"]
        print(f"{label}: {iv['mean']*1e6:.6f} [{lo*1e6:.6f}, {hi*1e6:.6f}] ({kind})")

    print("Descriptive gains in method order:", *METHODS)
    print("Calibration documents:", np.mean(calibration, axis=0) * 1e6)
    print("Other evaluation panel:", np.mean(crossed, axis=0) * 1e6)
    print("Polar loss minus two-block loss by selected steps, own and other evaluation panel")
    for group, rows in groups.items():
        print(f"{group}, {len(rows)} fits:", np.mean(rows, axis=0) * 1e6)
    print(f"Polar step above {steps[0]}: {polar_larger} fits")
    print(f"Two-block step half the positive polar step: {half_step} fits")
    original, rotated = np.mean(costs, axis=0)
    print(f"Mean even costs at {target}: {original*1e6:.6f}, {rotated*1e6:.6f}")
    print(f"Relative decrease in mean even cost: {1 - rotated/original:.4%}")


if __name__ == "__main__":
    main()
