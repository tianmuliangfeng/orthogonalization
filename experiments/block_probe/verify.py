"""Verify and summarize the exploratory frozen GPT-2 measurements.

Requires Python 3.10+ and NumPy. Use --input PATH or place measurements.json
next to this script. By default print JSON. With --output PATH save it there.
Bootstrap percentiles are pointwise. All differences are paired.
"""
import argparse
import hashlib
import json
from pathlib import Path

import numpy as np


SEED, DRAWS, DOCS, REPS = 47107, 10000, 32, 16
STEPS = (.005, .01)
GRID = [0.] + [.00015625 * 2**j for j in range(9)]
MATRICES = [(11, "key"), (11, "value"), (5, "key"), (5, "value")]
NAMES = [f"{layer}_{kind}" for layer, kind in MATRICES]
METHODS = ["polar", "two", "raw"]
FILES = {
    "weights": "248dfc3911869ec493c76e65bf2fcf7f615828b0254c12b473182f0f81d3a707",
    "tokenizer": "8414cab924d8b9b33013f0d221c5862f365ee9be39c5c2bfae8a5a9e970478a6",
    "validation": "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c",
    "test": "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
}
IDS = "11dbf7fe5ced8c0a7ee96b716948544f2cecd006211722fa25ec6e68322e9a0a"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def array(data, shape, positive=True):
    a = np.asarray(data, dtype=np.float64)
    require(a.shape == shape and np.isfinite(a).all(), "Unexpected shape or nonfinite measurements")
    require(not positive or (a > 0).all(), "Expected positive losses or scales")
    return a


def validate(info):
    require(info["complete"] is True and info["model"] == "openai-community/gpt2"
            and info["dataset"] == "Salesforce/wikitext-2-raw-v1" and info["files"] == FILES,
            "Incomplete run or unexpected input files")
    require(info["seed"] == SEED and info["reps"] == REPS and info["ratio"] == .5
            and tuple(info["steps"]) == STEPS, "Unexpected experimental design")
    ids = info["ids"]
    require([len(ids[k]) for k in "ABC"] == [16, 16, 32]
            and len(set().union(*(ids[k] for k in "ABC"))) == 64
            and hashlib.sha256(json.dumps(ids, sort_keys=True).encode()).hexdigest() == IDS,
            "Window identities, order or disjointness failed")
    rows = info["rows"]
    require([(r["layer"], r["kind"]) for r in rows] == MATRICES, "Wrong matrix order or count")
    controls = {}
    for label, r in zip(NAMES, rows):
        require(r["seed"] == SEED + 100*r["layer"] + (1 if r["kind"] == "key" else 2),
                "Wrong randomization seed")
        b = array(r["B"], (16,))
        c = array(r["C"], (DOCS,))
        require(1 < c.mean() < 8 and r["B"] == rows[0]["B"] and r["C"] == rows[0]["C"],
                "Baseline mismatch across matrices")
        mass = array(r["masses"], (2,))
        require(mass[0] >= mass[1], "Singular masses out of order")
        require(len(r["pairs"]) == REPS, "Missing paired measurements")
        gram = array([p["gram"] for p in r["pairs"]], (REPS,), positive=False)
        require(gram.min() >= 0 and gram.max() <= 1e-6, "Gram error out of range")
        for group in [r["polar"]] + [p["costs"] for p in r["pairs"]]:
            require(set(group) == set(map(str, STEPS)), "Missing amplitude")
            for t in STEPS:
                array(group[str(t)], (2, 2, DOCS))  # orientation, sign, article
        require(set(r["gains"]) == set(METHODS), "Missing allocation")
        picked = {}
        for method in METHODS:
            f = r["gains"][method]
            require(f["grid"] == GRID, "Unexpected amplitude grid")
            curve = array(f["calibration"], (len(GRID),))
            idx = int(np.argmin(curve))
            require(abs(curve[0] - b.mean()) < 1e-12 and GRID[idx] == f["t"],
                    "Calibration baseline or selected step mismatch")
            held = array(f["loss"], (DOCS,))
            require(idx != 0 or np.array_equal(held, c), "Non-baseline loss at zero")
            scale = float(array(f["scale"], ()))
            require(method != "polar" or abs(scale - 1) < 1e-10, "Polar normalization mismatch")
            picked[method] = dict(index=idx, amplitude=GRID[idx], scale=scale,
                                  calibration_gain=float(1e6*(curve[0]-curve[idx])))
        controls[label] = dict(seed=r["seed"], max_gram=float(gram.max()),
                               upper_half_mass_fraction=float(mass[0]/mass.sum()), selected=picked)
    return controls


def weights(rng, n):
    idx = rng.integers(n, size=(DRAWS, n))
    counts = np.bincount((idx + n*np.arange(DRAWS)[:, None]).ravel(), minlength=DRAWS*n)
    return counts.reshape(DRAWS, n) / n


def summarize(point, draws):
    lo, hi = np.percentile(draws, (2.5, 97.5))
    return {"mean": float(point), "lo95": float(lo), "hi95": float(hi)}


def contrasts(data, articles, permutations=None):
    """Unweighted matrices. One common article draw. Separate matrix permutation draws."""
    expected = (4, DOCS) if permutations is None else (4, REPS, DOCS)
    data = array(data, expected, positive=False)
    point = data.reshape(4, -1).mean(axis=1)
    article_draws = articles @ data.reshape(4, -1, DOCS).mean(axis=1).T
    if permutations is not None:
        # Crossed bootstrap. Both orientations, both signs and both amplitudes
        # use the same draw of the 16 randomizations within each matrix.
        crossed = np.column_stack([((permutations[i] @ data[i]) * articles).sum(axis=1)
                                   for i in range(4)])
    answers = {}
    for i, name in enumerate(NAMES + ["overall"]):
        center = point.mean() if i == 4 else point[i]
        doc = article_draws.mean(axis=1) if i == 4 else article_draws[:, i]
        answers[name] = summarize(center, doc)
        if permutations is not None:
            both = crossed.mean(axis=1) if i == 4 else crossed[:, i]
            answers[name] = {"crossed": summarize(center, both), "articles_only": answers[name]}
    return answers


def analyze(info):
    controls = validate(info)
    rng = np.random.Generator(np.random.PCG64(SEED))
    articles = weights(rng, DOCS)
    permutations = [weights(rng, REPS) for _ in MATRICES]
    rows = info["rows"]
    c = np.array([r["C"] for r in rows])
    out = {
        "units": "micro-nats per predicted token for losses, gains and even costs",
        "bootstrap": {
            "draws": DRAWS, "seed": SEED, "percentiles": [2.5, 97.5],
            "order": "PCG64. Shared article draws, then independent permutation draws in matrix order.",
            "matrices": NAMES, "article_count": DOCS, "permutation_count": REPS,
            "crossed": "Resample articles jointly and input permutations independently within each matrix.",
            "articles_only": "Resample articles jointly, conditioning on all perturbations.",
            "overall": "Arithmetic mean of the four matrix statistics within each draw.",
        },
        "scope": [
            "Exploratory pointwise intervals conditional on this checkpoint, the fitting and calibration articles, and these four matrices.",
            "No adjustment for multiple comparisons. The two amplitudes share articles and perturbations.",
            "The ordinary polar control has one signed row permutation per matrix. Only article resampling applies.",
            "Small finite differences can reflect floating-point error. Even costs alone do not identify a Hessian.",
            "Stored losses permit recomputing calibration decisions and statistics, not independently rebuilding directions or Gram matrices.",
            "A selected upper grid endpoint does not establish an unconstrained optimal amplitude or a training improvement.",
        ],
        "environment": {k: info[k] for k in ("model", "dataset", "torch", "gpu", "cuda", "numpy")},
        "test_baseline_nats_per_token": float(c.mean()), "grid": GRID,
        "checks": controls, "amplitudes": {},
    }
    out["selected_at_cap"] = sum(f["t"] == GRID[-1] for r in rows for f in r["gains"].values())
    out["selected_zero"] = sum(f["t"] == 0 for r in rows for f in r["gains"].values())
    out["max_relative_gram_error"] = max(v["max_gram"] for v in controls.values())
    swap_effects, polar_effects = [], []
    for t in STEPS:
        pairs = np.asarray([[pair["costs"][str(t)] for pair in r["pairs"]] for r in rows])
        # Matrix, randomization, direction, sign, article. Subtract baseline after sign averaging.
        ev = 1e6*(pairs.mean(axis=-2) - c[:, None, None, :])
        d, dp = ev[:, :, 0], ev[:, :, 1]
        polar = np.asarray([r["polar"][str(t)] for r in rows])
        pc = 1e6*(polar.mean(axis=-2) - c[:, None, :])
        original, rotated = pc[:, 0], pc[:, 1]
        swap_effects.append(d-dp)
        polar_effects.append(rotated-original)
        out["amplitudes"][str(t)] = {
            "D": contrasts(d, articles, permutations),
            "D_prime": contrasts(dp, articles, permutations),
            "D_minus_D_prime": contrasts(d-dp, articles, permutations),
            "polar": contrasts(original, articles),
            "permuted_polar": contrasts(rotated, articles),
            "permuted_minus_polar": contrasts(rotated-original, articles),
        }
    # A paired diagnostic of quadratic scaling, with no pooling of amplitudes.
    out["at_0.01_minus_four_times_at_0.005"] = {
        "D_minus_D_prime": contrasts(swap_effects[1]-4*swap_effects[0], articles, permutations),
        "permuted_minus_polar": contrasts(polar_effects[1]-4*polar_effects[0], articles),
    }
    gains = {k: 1e6*(c-np.array([r["gains"][k]["loss"] for r in rows])) for k in METHODS}
    out["gains_over_zero"] = {k: contrasts(g, articles) for k, g in gains.items()}
    out["loss_differences"] = {
        f"{left}_minus_{right}": contrasts(gains[right]-gains[left], articles)
        for left, right in (("polar", "two"), ("polar", "raw"), ("raw", "two"))
    }
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path(__file__).resolve().with_name("measurements.json"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.output and args.output.resolve() == args.input.resolve():
        raise ValueError("Choose an output path distinct from the measurement file")
    contents = args.input.read_bytes()
    out = analyze(json.loads(contents))
    out["measurement_sha256"] = hashlib.sha256(contents).hexdigest()
    text = json.dumps(out, indent=2, allow_nan=False) + "\n"
    if args.output:
        args.output.write_bytes(text.encode("utf-8"))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()

