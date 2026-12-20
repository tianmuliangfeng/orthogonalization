"""Exploratory prediction of step-768 even costs from earlier training stages.

Run beside analyze_main.py or supply its directory via --empirical-dir.
All costs and absolute errors are in micro-nats per token. No checkpoint
or raw text is needed. The folds are post hoc, not a new primary test.
"""
import argparse
import itertools
import json
from pathlib import Path
import sys

import numpy as np

H = .0025
STEPS = (H, .01, .04)
ORIENTATIONS = ("identity", "perm1", "perm2")
SEEDS = (20261121, 20261122, 20261123)
BLOCKS = (0, 5, 11)


def even(item, base):
    return 1e6 * (np.add(item["plus"], item["minus"]) / 2 - base)


def measurements():
    from analyze_main import CONFIG, DATA, doc_ids, fingerprint, read, require

    design = read(CONFIG)
    panel_names = design["panels"]["ids"]
    probe = design["probe"]
    require(probe["radial_steps"] == list(STEPS) and probe["curvature_step"] == H
            and probe["rotation_seeds"] == [104729, 130363], "Unexpected design")
    panels = read(DATA / "document-panels.json")
    docs = [doc_ids(panels[p]) for p in panel_names]
    unique = {d for p in docs for k in "ABC" for d in p[k]}
    require(len(docs) == 2 and len(unique) == 448, "Panel overlap")
    fits = list(itertools.product(SEEDS, range(2), BLOCKS, ("k", "v")))
    earlier = np.empty((2, len(fits), 3, 128))
    anchor = np.empty(len(fits))
    target = np.empty((len(STEPS), len(fits), 3, 128))
    for i, (seed, panel, block, kind) in enumerate(fits):
        name = f"layers.{block}.attn.{kind}_proj.weight"
        for j, stage in enumerate((192, 576, 768)):
            pid = panel_names[panel]
            row = read(DATA / "runs" / f"seed_{seed}/step_{stage:04d}/{pid}/layers/{name}.json")
            saved = row.pop("record_sha256")
            require(saved == fingerprint(row) and row["docs"] == docs[panel]
                    and (row["seed"], row["panel_id"], row["matrix"], row["step"])
                    == (seed, pid, name, stage), "Record or document mismatch")
            costs = {(r["t"], r["rotation"]): even(r, row["base"]["C"]) for r in row["radial"]}
            require(set(costs) == set(itertools.product(STEPS, ORIENTATIONS)), "Incomplete sweep")
            if stage != 768:
                earlier[j, i] = [costs[H, k] for k in ORIENTATIONS]
                continue
            f = row["evaluated"]["polar"]
            require(f["curvature_step"] == H, "Wrong calibration step")
            anchor[i] = 1e6 * np.mean(np.add(f["calibration_plus"], f["calibration_minus"])
                                      / 2 - row["base"]["B"])
            for k, t in enumerate(STEPS):
                target[k, i] = [costs[t, o] for o in ORIENTATIONS]
    return fits, earlier, anchor, target, design["analysis"]["bootstrap"]


def transfer(fits, earlier, weights):
    # Index axes for earlier are stage, fit, orientation, document.
    # Keep only sources from another seed, another panel and another block.
    masks = np.array([[all(a != b for a, b in zip(x[:3], y[:3])) for y in fits] for x in fits])
    if not np.all(masks.sum(axis=1) == 8):
        raise ValueError("Expected 8 fits per earlier stage")
    panels = np.array([f[1] for f in fits])
    means = np.empty((len(weights), 2, len(fits), 3))
    for p in range(2):
        data = earlier[:, panels == p].reshape(-1, 128)
        means[:, :, panels == p, :] = (weights[:, p] @ data.T).reshape(-1, 2, 18, 3)
    # Pool before dividing so an individual tiny curvature is never a denominator.
    # Use only the other signed permutation at each source fit.
    pooled = (masks / 8) @ means.mean(axis=1)
    if np.any(pooled[..., 0] <= 0):
        raise ValueError("Nonpositive pooled denominator")
    return pooled[..., 2:0:-1] / pooled[..., :1]


def scores(x, y, q, rho):
    # Axes: resample, fit, signed permutation, [document].
    # A common prediction z has (|x-z|+|y-z|)/2 >= |x-y|/2 with equality
    # for any z between x and y, including an oracle given the test outcomes.
    best_common = np.abs(x - y) / 2
    predicted = (np.abs(x - q) + np.abs(y - q * rho)) / 2
    zero_rotated = (np.abs(x - q) + np.abs(y)) / 2
    return {
        "oracle_common": best_common,
        "transfer": predicted,
        "zero_rotated": zero_rotated,
        "common_minus_transfer": best_common - predicted,
        "zero_rotated_minus_transfer": zero_rotated - predicted,
        "contrast_error": np.abs((y - x) - (rho - 1) * q),
        "contrast_error_zero_rotated": np.abs((y - x) + q),
    }


def summarize(samples):
    return dict(observed=float(samples[0]), percentile95=np.percentile(samples[1:], [2.5, 97.5]).tolist())


def fit_mean_report(target, q, rho, weights, panels, blocks):
    means = np.empty((len(weights), len(panels), 3))
    for p in range(2):
        data = target[panels == p].reshape(-1, 128)
        means[:, panels == p] = (weights[:, p] @ data.T).reshape(-1, 18, 3)
    metrics = scores(means[..., :1], means[..., 1:], q, rho)
    return dict(
        errors={k: summarize(v.mean(axis=(1, 2))) for k, v in metrics.items()},
        block_errors={str(b): {k: float(v[0, blocks == b].mean()) for k, v in metrics.items()}
                      for b in BLOCKS},
        pairs_better={k: int((v[0] > 0).sum()) for k, v in metrics.items() if k.endswith("_minus_transfer")},
    )


def document_report(target, q, rho, weights, panels):
    # Compute absolute errors before averaging the documents. The two panels
    # swap roles, so every resample must re-estimate the source ratios as well.
    chunks = []
    for lo in range(0, len(weights), 100):
        idx = slice(lo, lo + 100)
        w = weights[idx][:, panels, None, :]
        vals = scores(target[None, :, :1, :], target[None, :, 1:, :], q[..., None], rho[idx, ..., None])
        chunks.append({k: (v * w).sum(axis=-1).mean(axis=(1, 2)) for k, v in vals.items()})
        if lo == 0:
            counts = {k: int((v[0].mean(axis=-1) > 0).sum())
                      for k, v in vals.items() if k.endswith("_minus_transfer")}
    return dict(errors={k: summarize(np.concatenate([c[k] for c in chunks])) for k in chunks[0]},
                pairs_better=counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--empirical-dir", type=Path, default=Path(__file__).resolve().parent)
    sys.path.insert(0, str(parser.parse_args().empirical_dir.resolve()))
    from analyze_main import PairedBootstrap
    fits, earlier, anchor, target, settings = measurements()
    panels = np.array([f[1] for f in fits])
    blocks = np.array([f[2] for f in fits])
    boot = PairedBootstrap(range(2), 128, settings)
    weights = np.concatenate([np.full((1, 2, 128), 1/128), np.stack([boot.weights[p] for p in range(2)], axis=1)])
    rho = transfer(fits, earlier, weights)
    out = dict(study="Exploratory earlier-to-final direction transfer", units="micro-nats per predicted token",
               intervals="Pointwise document resampling percentiles conditional on A, B and fixed runs",
               replicates=settings["replicates"], seed=settings["seed"], pairs=len(fits)*2,
               source_ratios=dict(mean=float(rho[0].mean()), minimum=float(rho[0].min()),
                                  maximum=float(rho[0].max())), fit_means={})
    for j, t in enumerate(STEPS):
        q = anchor[None, :, None] * (t / H)**2
        out["fit_means"][str(t)] = fit_mean_report(target[j], q, rho, weights, panels, blocks)
        if t == .01:
            out["document_errors_at_0.01"] = document_report(target[j], q, rho, weights, panels)
    print(json.dumps(out, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()

