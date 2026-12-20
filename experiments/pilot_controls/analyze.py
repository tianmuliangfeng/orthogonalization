"""Exploratory step-192 controls, conditional on the fixed fits and permutations."""
import json
from pathlib import Path

import numpy as np


SEEDS = (20261121, 20261122, 20261123)
METHODS = ("polar", "two_block", "raw")


def vector(values):
    x = np.asarray(values, dtype=np.float64)
    if x.shape != (16,) or not np.isfinite(x).all():
        raise ValueError("Expected 16 finite evaluation losses")
    return x


def analyze(records):
    if tuple(row["seed"] for row in records) != SEEDS:
        raise ValueError("Unexpected initialization seeds")
    docs = records[0]["docs"]["C"]
    if len(docs) != 16 or len(set(docs)) != 16:
        raise ValueError("Expected 16 distinct evaluation documents")
    for row in records:
        if row["step"] != 192 or row["docs"]["C"] != docs:
            raise ValueError("Expected step 192 and the same ordered evaluation documents")

    draws = np.random.default_rng(11781).integers(0, 16, (10000, 16))

    def interval(x):
        # Average over fixed factors first. Resample the shared documents only.
        y = 1e6 * vector(x)
        lo, hi = np.quantile(y[draws].mean(axis=1), [0.025, 0.975])
        return dict(mean=float(y.mean()), lo95=float(lo), hi95=float(hi))

    def even(row, matrix, rotation):
        item = row["matrices"][matrix]["rotations"][rotation]
        return (vector(item["minus"]) + vector(item["plus"])) / 2 - vector(row["base"]["C"])

    rotations = {}
    for label, matrices in (("k", ("k",)), ("v", ("v",)), ("up", ("up",)),
                            ("gate", ("gate",)), ("kv", ("k", "v"))):
        def cost(*names):
            return np.mean([even(r, m, n) for r in records for m in matrices for n in names], axis=0)

        original = cost("identity")
        global_cost = cost("global1", "global2")
        global_delta = global_cost - original
        stats = dict(original=interval(original), global_cost=interval(global_cost),
                     global_minus_original=interval(global_delta))
        if label in ("k", "v", "kv"):
            within = cost("within1", "within2")
            within_delta = within - original
            stats.update(within_cost=interval(within), within_minus_original=interval(within_delta),
                         within_minus_global=interval(within - global_cost))
            # A descriptive ratio of mean contrasts, with no attribution interpretation.
            denom = global_delta.mean()
            stats["within_to_global_mean_contrast_ratio"] = (
                float(within_delta.mean() / denom) if denom != 0 else None)
        rotations[label] = stats

    fits = {}
    for source in ("gradient", "nesterov"):
        gains, counts = {}, {}
        for method in METHODS:
            values, steps = [], []
            for row in records:
                for matrix in ("k", "v"):
                    fit = row["matrices"][matrix]["fits"][source][method]
                    steps.append(float(fit["t"]))
                    values.append(vector(row["base"]["C"]) - vector(fit["loss"]))
            if not np.isfinite(steps).all():
                raise ValueError("Nonfinite step")
            counts[method] = int(np.count_nonzero(steps))
            gains[method] = np.mean(values, axis=0)
        # A loss difference is the negative of the corresponding gain difference.
        pairs = (("polar", "two_block"), ("polar", "raw"), ("raw", "two_block"))
        fits[source] = dict(
            nonzero_steps_out_of_six=counts,
            gain_over_zero={m: interval(gains[m]) for m in METHODS},
            loss_differences={f"{a}_minus_{b}": interval(gains[b] - gains[a]) for a, b in pairs},
        )
    return dict(study="Exploratory step-192 controls", units="micro-nats per token except counts and ratios",
                intervals="Pointwise 95% paired document percentiles conditional on the fixed models and fits",
                evaluation_documents=16, bootstrap_replicates=10000, bootstrap_seed=11781,
                rotations=rotations, kv_fits=fits)


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent / "records"
    rows = [json.loads((folder / f"seed_{s}.json").read_text(encoding="utf-8-sig")) for s in SEEDS]
    print(json.dumps(analyze(rows), indent=2, allow_nan=False))
