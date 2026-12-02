"""Analyze frozen-checkpoint probes using document-paired contrasts.

Each checkpoint uses one sample of held-out documents and fixed matrices.
The same bootstrap document draws are applied to every contrast for that
checkpoint. All intervals condition on the fitted directions and calibration
documents. The two training seeds are reported separately.
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import random
from collections import defaultdict
from operator import mul
from pathlib import Path
from statistics import fmean, stdev


METHODS = ("polar", "two_block", "gradient")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def finite(value, field):
    number = float(value)
    require(math.isfinite(number), f"nonfinite value in {field}")
    return number


def vector(values, count, field):
    require(isinstance(values, list) and len(values) == count, f"wrong length in {field}")
    return [finite(value, field) for value in values]


def difference(first, second):
    return [x - y for x, y in zip(first, second, strict=True)]


def averaged(values):
    return [fmean(v) for v in zip(*values, strict=True)]


def quantile(sorted_values, probability):
    offset = probability * (len(sorted_values) - 1)
    left = math.floor(offset)
    right = math.ceil(offset)
    return sorted_values[left] + (offset - left) * (sorted_values[right] - sorted_values[left])


class DocumentBootstrap:
    def __init__(self, n, repeats, seed):
        require(n >= 2, "at least two independent held-out documents required")
        self.n = n
        rng = random.Random(seed)
        self.counts = []
        for _ in range(repeats):
            counts = [0] * n
            for _ in range(n):
                counts[rng.randrange(n)] += 1
            self.counts.append(counts)

    def estimates(self, values):
        return [sum(map(mul, counts, values)) / self.n for counts in self.counts]

    def interval(self, values):
        estimates = sorted(self.estimates(values))
        return {"mean": fmean(values), "lo95": quantile(estimates, .025),
                "hi95": quantile(estimates, .975)}


def read_units(directory, expected_seeds, expected_count):
    units = defaultdict(dict)
    seed_docs = {}
    for path in sorted(directory.rglob("layers/*.json")):
        unit = json.loads(path.read_text(encoding="utf-8"))
        contract_file = path.parent.parent / "run.json"
        if contract_file.is_file():
            contract = json.loads(contract_file.read_text(encoding="utf-8"))
            digest = hashlib.sha256(json.dumps(contract, sort_keys=True, allow_nan=False).encode()).hexdigest()
            require(unit["identity"] == digest and int(unit["seed"]) == contract["seed"],
                    f"record incompatible with run.json in {path}")
            require(unit["grid"] == contract["grid"], f"grid differs from run.json in {path}")
            expected_radial = {("identity" if i == 0 else f"perm{i}", t)
                               for i in range(1 + len(contract["rotations"])) for t in contract["radial_steps"]}
            require({(r["rotation"], r["t"]) for r in unit["radial"]} == expected_radial,
                    f"missing rotation or radial scale in {path}")
            require(unit["restoration_max_ce_error"] <= 1e-6, f"weight restoration error in {path}")
        seed = int(unit["seed"])
        name = unit["matrix"]
        require(name not in units[seed], f"duplicate unit {seed}, {name} under {directory}")
        require(set(unit["docs"]) >= {"A", "B", "C"}, f"missing document panel in {path}")
        doc_lists = {k: unit["docs"][k] for k in ("A", "B", "C")}
        flat = [json.dumps(key, sort_keys=True) for panel in doc_lists.values() for key in panel]
        require(all(doc_lists.values()) and len(flat) == len(set(flat)), f"overlapping documents in {path}")
        if seed in seed_docs:
            require(doc_lists == seed_docs[seed], f"inconsistent document panel/order in {path}")
        if expected_count is not None:
            require(len(unit["radial"]) > 0, f"radial experiment missing in {path}")
        seed_docs[seed] = doc_lists
        units[seed][name] = unit
    require(bool(units), f"no layers/*.json found under {directory}")
    if expected_seeds:
        require(set(expected_seeds) == set(units), f"expected {expected_seeds}, found seeds {sorted(units)}")
    first = set(next(iter(units.values())))
    for seed, matrices in units.items():
        require(set(matrices) == first, f"matrix set differs at seed {seed}")
    used_documents = set()
    for seed, panels in seed_docs.items():
        documents = {json.dumps(key, sort_keys=True) for panel in panels.values() for key in panel}
        require(not documents.intersection(used_documents), f"document reuse across seeds at {seed}")
        used_documents.update(documents)
    if expected_count is not None:
        require(len(first) == expected_count, f"expected {expected_count} distinct matrices, found {len(first)}")
    return units, seed_docs


def analyze_gains(unit, bootstrap):
    seed, matrix = unit["seed"], unit["matrix"]
    base_c = vector(unit["base"]["C"], len(unit["docs"]["C"]), "base.C")
    n_b = len(unit["docs"]["B"])
    base_b = vector(unit["base"]["B"], n_b, "base.B")
    grid = {finite(t, "grid") for t in unit["grid"]}
    require(0 in grid and all(t >= 0 for t in grid), f"invalid nonnegative grid for {matrix}")
    require(set(unit["selection"]) == set(METHODS) == set(unit["evaluated"]), f"methods in {matrix}")
    actual = {}
    predictions = []
    for method in METHODS:
        evaluation = unit["evaluated"][method]
        selection = unit["selection"][method]
        t = finite(evaluation["t"], "evaluated.t")
        calibration = {float(key): vector(v, n_b, "selection.losses") for key, v in selection["losses"].items()}
        # Some exports store the zero-step baseline just once under base.B.
        calibration.setdefault(0., base_b)
        require(t == float(selection["t"]) and set(calibration) == grid and t in grid,
                f"calibration grid or selected scale mismatch for {matrix} {method}")
        means = {amp: fmean(v) for amp, v in calibration.items()}
        require(means[t] <= min(means.values()) + 1e-8, f"selected scale loses on B: {matrix} {method}")
        require(max(abs(x) for x in difference(calibration[0.], base_b)) <= 1e-7, "zero-step baseline B")
        heldout_loss = vector(evaluation["loss"], len(base_c), "evaluated.loss")
        actual[method] = difference(base_c, heldout_loss)
        if t == 0.:
            require(max(abs(x) for x in actual[method]) <= 1e-7, "zero-step baseline C")
        linear = finite(evaluation["linear_gain"], "linear_gain")
        quadratic = finite(evaluation["quadratic_gain"], "quadratic_gain")
        if "calibration_plus" in evaluation:
            plus = vector(evaluation["calibration_plus"], n_b, "calibration_plus")
            minus = vector(evaluation["calibration_minus"], n_b, "calibration_minus")
            h = evaluation["curvature_step"]
            curvature = (fmean(plus) + fmean(minus) - 2 * fmean(base_b)) / h**2
            require(math.isclose(linear, t * evaluation["test_directional_inner_product"], abs_tol=1e-11),
                    "heldout linear prediction mismatch")
            require(math.isclose(quadratic, linear - .5 * t**2 * curvature, abs_tol=1e-11),
                    "calibration quadratic prediction mismatch")
        mean_gain = fmean(actual[method])
        predictions.append({"seed": seed, "matrix": matrix, "method": method, "chosen_scale": t,
                            "grid_location": "zero" if t == 0 else "upper" if t == max(grid) else "interior",
                            "calibration_gain": fmean(base_b) - means[t],
                            "actual_gain": mean_gain, "linear_gain": linear, "quadratic_gain": quadratic,
                            "actual_minus_linear": mean_gain - linear,
                            "actual_minus_quadratic": mean_gain - quadratic})
    contrasts = {f"{method}_minus_no_step": value for method, value in actual.items()}
    for first, second in (("two_block", "polar"), ("gradient", "polar"), ("two_block", "gradient")):
        contrasts[f"{first}_minus_{second}"] = difference(actual[first], actual[second])
    rows = [{"seed": seed, "matrix": matrix, "contrast": k, **bootstrap.interval(v)}
            for k, v in contrasts.items()]
    return contrasts, rows, predictions


def radial_costs(unit):
    base_c = unit["base"]["C"]
    by_pair = defaultdict(dict)
    for probe in unit["radial"]:
        t = finite(probe["t"], "radial.t")
        require(t > 0, "radial probe scale must be positive")
        group = by_pair[probe["direction"], t]
        rotation = probe["rotation"]
        require(rotation not in group, "duplicate radial rotation")
        plus = vector(probe["plus"], len(base_c), "radial.plus")
        minus = vector(probe["minus"], len(base_c), "radial.minus")
        group[rotation] = [(p + m) / 2 - base for p, m, base in zip(plus, minus, base_c, strict=True)]
    for (direction, t), group in sorted(by_pair.items()):
        require("identity" in group and len(group) >= 2, "unpaired radial orientation")
        for name, rotated in group.items():
            if name != "identity":
                yield direction, t, name, group["identity"], rotated


def summarize_seed(seed, matrices, bootstrap, require_complete=False):
    paired_rows, prediction_rows, radial_rows, radial_samples = [], [], [], []
    layered = defaultdict(list)
    radial_set = None
    for name, unit in sorted(matrices.items()):
        contrasts, rows, predictions = analyze_gains(unit, bootstrap)
        paired_rows.extend(rows)
        prediction_rows.extend(predictions)
        for key, values in contrasts.items():
            layered[key].append(values)
        shape = set()
        for direction, t, rotation, identity, rotated in radial_costs(unit):
            shape.add((direction, t, rotation))
            gap = difference(rotated, identity)
            radial_samples.append(gap)
            radial_rows.append({"seed":seed, "matrix":name, "direction":direction, "t":t,
                                "rotation":rotation, "identity_even_cost":fmean(identity),
                                "rotated_even_cost":fmean(rotated), "difference":fmean(gap)})
        if require_complete:
            if radial_set is None:
                radial_set = shape
            else:
                # Radius multipliers can be matrix-specific. Compare counts per
                # (direction, orientation), allowing amplitude units to differ.
                require(sorted((d,o) for d,_,o in shape) == sorted((d,o) for d,_,o in radial_set),
                        f"radial probe counts differ at {seed}/{name}")
    grouped = {key: bootstrap.interval(averaged(values)) for key, values in layered.items()}
    for key, stats in grouped.items():
        paired_rows.append({"seed": seed, "matrix": "mean_of_fixed_matrices", "contrast": key, **stats})
    maxima = [0.] * len(bootstrap.counts)
    ses = []
    for gap, row in zip(radial_samples, radial_rows, strict=True):
        center = row["difference"]
        se = stdev(gap) / math.sqrt(len(gap))
        ses.append(se)
        estimates = bootstrap.estimates(gap)
        if se > 0:
            for i, value in enumerate(estimates):
                maxima[i] = max(maxima[i], abs(value - center) / se)
        estimates.sort()
        row.update(lo95=quantile(estimates, .025), hi95=quantile(estimates, .975))
    critical = quantile(sorted(maxima), .95)
    for row, se in zip(radial_rows, ses, strict=True):
        row["simul_lo95"] = row["difference"] - critical * se
        row["simul_hi95"] = row["difference"] + critical * se
    compared = [p for p in prediction_rows if p["chosen_scale"] > 0]
    predict = {f"{model}_mae_nonzero_steps": fmean(abs(p[f"actual_minus_{model}"]) for p in compared)
               if compared else None for model in ("linear", "quadratic")}
    gain_models = {}
    for name in matrices:
        ps = {p["method"]:p for p in prediction_rows if p["matrix"] == name}
        gain_models[name] = {k:ps["two_block"][k] - ps["polar"][k]
                             for k in ("actual_gain", "linear_gain", "quadratic_gain")}
    contrast_means = {k:fmean(gain[k] for gain in gain_models.values()) for k in
                      ("actual_gain", "linear_gain", "quadratic_gain")}
    contrast_errors = {f"{model}_contrast_mae":fmean(abs(gain["actual_gain"] - gain[f"{model}_gain"])
                                                          for gain in gain_models.values())
                       for model in ("linear", "quadratic")}
    summary = {"n_C_documents":bootstrap.n, "n_matrices":len(matrices),
               "primary_two_block_gain_over_polar":grouped["two_block_minus_polar"],
               "comparison_with_gradient":grouped["two_block_minus_gradient"],
               "primary_contrast_mean_actual_and_model":contrast_means, **contrast_errors,
               "n_grid_upper_selected":sum(p["grid_location"] == "upper" for p in prediction_rows),
               "n_grid_zero_selected":sum(p["grid_location"] == "zero" for p in prediction_rows),
               "n_selected_nonzero_scales":len(compared), **predict,
               "radial_family_comparisons":len(radial_rows), "radial_family_critical_value":critical,
               "radial_signed_differences_excluding_zero_simultaneously":
                   sum(r["simul_lo95"] > 0 or r["simul_hi95"] < 0 for r in radial_rows)}
    return paired_rows, prediction_rows, radial_rows, summary


def write_rows(path, rows):
    if rows:
        with path.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)


def geometry_rows(units, paired_rows):
    primary = {(r["seed"], r["matrix"]): r["mean"] for r in paired_rows
               if r["contrast"] == "two_block_minus_polar"}
    rows = []
    for seed, matrices in sorted(units.items()):
        for name, unit in sorted(matrices.items()):
            if "diagnostics" not in unit:
                continue
            d = unit["diagnostics"]
            n = d["n"]
            s = vector(d["singular_values"], n, "diagnostics.singular_values")
            require(s == sorted(s, reverse=True) and s[0] > 0 and s[-1] >= 0,
                    f"invalid SVD at {seed}/{name}")
            dispersion = math.sqrt(n * sum(x*x for x in s)) / sum(s)
            require(math.isclose(d["dispersion"], dispersion, rel_tol=1e-8), "dispersion mismatch")
            for norm in d["direction_norms"].values():
                require(math.isclose(norm, math.sqrt(n), rel_tol=1e-6), "unequal direction norms")
            activation = d["activation_A"]
            share = activation["top_half_angular_energy_fraction_weighted_by_radius_squared"]
            require(0 <= share <= 1 and activation["radius_cv"] >= 0, "invalid activation statistics")
            rows.append({"seed": seed, "matrix": name, "width": n, "rank_fp32":d["rank_fp32"],
                         "rank_fp64":d["rank_fp64"], "gradient_dispersion":dispersion,
                         "mean_sigma_top_half":d["block_means"][0],
                         "mean_sigma_bottom_half":d["block_means"][1],
                         "activation_radius_cv":activation["radius_cv"],
                         "activation_stable_rank":activation["stable_rank"],
                         "activation_energy_top_half":share,
                         "actual_two_block_gain_over_polar":primary[seed, name],
                         "restoration_max_ce_error":unit["restoration_max_ce_error"]})
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True, help="tree containing each seed's layers/*.json")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--expect-seeds", type=int, nargs="+")
    parser.add_argument("--expect-matrices", type=int)
    parser.add_argument("--panels", type=Path, help="verify formal A100 runs against frozen seed_<seed>.json panels")
    parser.add_argument("--repeats", type=int, default=5000)
    parser.add_argument("--bootstrap-seed", type=int, default=11781)
    args = parser.parse_args()
    require(args.repeats >= 200, "too few resamples for percentile intervals")
    units, panels = read_units(args.input, args.expect_seeds, args.expect_matrices)
    if args.panels is not None:
        for path in sorted(args.input.rglob("layers/*.json")):
            unit = json.loads(path.read_text(encoding="utf-8"))
            seed = int(unit["seed"])
            contract = json.loads((path.parent.parent / "run.json").read_text(encoding="utf-8"))
            panel = json.loads((args.panels / f"seed_{seed}.json").read_text(encoding="utf-8"))
            digest = hashlib.sha256(json.dumps(panel, sort_keys=True, allow_nan=False).encode()).hexdigest()
            require(contract["smoke"] is False and "A100" in contract["device"] and contract["panels"] == digest,
                    f"expected verified A100 run on specified frozen panel at {path}")
            for key, role in zip("ABC", ("gradient", "calibration", "test")):
                require(panels[seed][key] == [doc["doc_id"] for doc in panel["panels"][role]],
                        f"wrong document identity or order in {path}")
    paired, predictions, radial = [], [], []
    summary = {"units":"natural-log cross entropy per token, equal weight per document",
               "bootstrap_repeats":args.repeats, "bootstrap_seed":args.bootstrap_seed,
               "scope":"Intervals condition on the named checkpoint, matrices, directions and calibration panels.",
               "pairing":"Every bootstrap draw resamples whole held-out documents jointly across matrices and directions.",
               "radial_bands":"95% max-standardized centered bootstrap bands across one seed's signed rotated-minus-identity contrasts.",
               "seeds":{}}
    for seed, matrices in sorted(units.items()):
        bootstrap = DocumentBootstrap(len(panels[seed]["C"]), args.repeats, args.bootstrap_seed + seed)
        a,b,c,s = summarize_seed(seed, matrices, bootstrap, args.expect_matrices is not None)
        paired.extend(a)
        predictions.extend(b)
        radial.extend(c)
        summary["seeds"][str(seed)] = s
    args.output.mkdir(parents=True, exist_ok=True)
    write_rows(args.output / "paired.csv", paired)
    write_rows(args.output / "predictions.csv", predictions)
    write_rows(args.output / "radial.csv", radial)
    write_rows(args.output / "geometry.csv", geometry_rows(units, paired))
    (args.output / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, allow_nan=False, indent=2) + "\n",
                                               encoding="utf-8")
    print(json.dumps(summary["seeds"], allow_nan=False, indent=2))


if __name__ == "__main__":
    main()
