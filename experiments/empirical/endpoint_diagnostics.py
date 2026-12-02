"""Recompute the step-768 descriptive diagnostics from the per-fit long768_v1 records."""
import argparse
import hashlib
import json
from collections import defaultdict
from itertools import product
from math import sqrt
from pathlib import Path
from statistics import fmean


def read_records(directory):
    for seed, panel, block, proj in product(
        (20261121, 20261122, 20261123), (1, 2), (0, 5, 11), ("k", "v")
    ):
        matrix = f"layers.{block}.attn.{proj}_proj.weight"
        path = directory / f"seed_{seed}/step_0768/panel_{panel}/layers/{matrix}.json"
        row = json.loads(path.read_text(encoding="utf8"))
        saved_hash = row.pop("record_sha256")
        contents = json.dumps(row, sort_keys=True, allow_nan=False).encode()
        identity = row["seed"], row["step"], row["panel_id"], row["matrix"]
        if identity != (seed, 768, f"panel_{panel}", matrix):
            raise ValueError(f"Unexpected fit identity in {path}")
        if hashlib.sha256(contents).hexdigest() != saved_hash:
            raise ValueError(f"Record checksum mismatch in {path}")
        yield row


def gain_terms(row, method):
    fit = row["evaluated"][method]
    step, h = fit["t"], fit["curvature_step"]
    actual = fmean(base - loss for base, loss in zip(row["base"]["C"], fit["loss"], strict=True))
    linear = step * fit["test_directional_inner_product"]
    curvature = (fmean(fit["calibration_plus"]) + fmean(fit["calibration_minus"])
                 - 2 * fmean(row["base"]["B"])) / h**2
    return {"actual": actual, "linear": linear, "remainder": linear - actual,
            "quadratic": linear - step**2 * curvature / 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runs", type=Path, help="Directory containing the three seed_* folders")
    summaries, ranges, rotations = defaultdict(list), defaultdict(list), defaultdict(list)
    by_step_choice = defaultdict(list)
    for row in read_records(parser.parse_args().runs):
        terms = {key: gain_terms(row, key) for key in ("polar", "two_block")}
        for term in terms["polar"]:
            diff = terms["two_block"][term] - terms["polar"][term]
            for method in terms:
                summaries[f"{method} {term}"].append(1e6 * terms[method][term])
            summaries[f"two_block - polar {term}"].append(1e6 * diff)
        actual = summaries["two_block - polar actual"][-1]
        polar_t, two_t = (row["evaluated"][method]["t"] for method in ("polar", "two_block"))
        if polar_t == two_t:
            choice = "both zero" if polar_t == 0 else "equal positive"
        else:
            choice = "unequal"
        by_step_choice[choice].append(actual)
        for estimator in ("linear", "quadratic"):
            predicted = summaries[f"two_block - polar {estimator}"][-1]
            summaries[f"{estimator} absolute error in gain contrast"].append(abs(predicted - actual))

        diag = row["diagnostics"]
        activation = diag["activation_A"]
        energy = activation["top_half_angular_energy_fraction_weighted_by_radius_squared"]
        mu, nu = diag["block_means"]
        ranges["input radius coefficient of variation"].append(activation["radius_cv"])
        ranges["top-half input energy fraction"].append(energy)
        ranges["two-block/polar RMS displacement"].append(
            sqrt(2 * (energy * mu**2 + (1 - energy) * nu**2) / (mu**2 + nu**2)))

        costs = {}
        for entry in row["radial"]:
            triple = zip(entry["plus"], entry["minus"], row["base"]["C"], strict=True)
            costs[entry["t"], entry["rotation"]] = fmean((p + m)/2 - b for p, m, b in triple)
        for t in (0.0025, 0.01, 0.04):
            original = costs[t, "identity"]
            rotated = (costs[t, "perm1"] + costs[t, "perm2"]) / 2
            rotations[t, "original even cost (micro-nats/token)"].append(1e6 * original)
            rotations[t, "rotated even cost (micro-nats/token)"].append(1e6 * rotated)
            rotations[t, "2R/t^2 (nats/token per squared amplitude)"].append(2*(rotated-original)/t**2)

    print("Step 768, equally weighted means over 36 fits, gains in micro-nats/token")
    for key, values in summaries.items():
        print(f"{key}: {fmean(values):.6f}")
    for choice, values in by_step_choice.items():
        print(f"{choice} step, {len(values)} fits, gain contrast {fmean(values):.6f}")
    for key, values in ranges.items():
        print(f"{key}: min {min(values):.6f}, max {max(values):.6f}")
    for (t, key), values in rotations.items():
        print(f"t={t}, {key}: {fmean(values):.6f}")
    bounds = (fmean(rotations[0.01, f"{label} even cost (micro-nats/token)"])
              for label in ("original", "rotated"))
    original, rotated = bounds
    print(f"t=0.01, maximum mean error lower bound (micro-nats/token): {abs(original-rotated)/2:.6f}")


if __name__ == "__main__":
    main()
