"""Recompute the registered three-stage checkpoint statistics from frozen per-document measurements."""
import argparse
import csv
import hashlib
import itertools
import json
import os
import re
from pathlib import Path
from statistics import fmean, stdev
from tempfile import TemporaryDirectory

from analyze_pilot import METHODS, radial_costs, require


DATA = Path(__file__).resolve().parents[1] / "data" / "measurements"
CONFIG = DATA / "design.json"


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(4 << 20), b""):
            h.update(block)
    return h.hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, allow_nan=False).encode()).hexdigest()


class PairedBootstrap:
    """One common 128-column resampling matrix per panel, shared by all statistics."""

    def __init__(self, ids, docs, settings):
        import numpy as np
        self.np = np
        rng = np.random.Generator(np.random.PCG64(settings["seed"]))
        self.weights = {}
        for panel in ids:
            indices = rng.integers(docs, size=(settings["replicates"], docs))
            offsets = np.arange(indices.shape[0])[:, None] * docs
            counts = np.bincount((indices + offsets).ravel(), minlength=indices.size).reshape(indices.shape)
            self.weights[panel] = counts.astype(np.float64) / docs

    def summarize(self, per_panel, simultaneous=False):
        """Each input array is [documents, contrasts]. Equal weights per supplied panel."""
        np = self.np
        centers, draws, variances = [], [], []
        for panel, data in per_panel.items():
            data = np.asarray(data, dtype=np.float64)
            require(data.ndim == 2 and len(data) == self.weights[panel].shape[1]
                    and np.isfinite(data).all(), f"Nonfinite or malformed contrast in {panel}")
            # Subtract a reference first so constant-but-nonbinary values have exactly zero variance.
            shift = data - data[0]
            average = shift.mean(axis=0)
            centers.append(data[0] + average)
            draws.append(self.weights[panel] @ shift - average)
            variances.append(shift.var(axis=0, ddof=1) / len(data))
        center = np.mean(centers, axis=0)
        perturb = np.mean(draws, axis=0)
        se = np.sqrt(np.sum(variances, axis=0)) / len(per_panel)
        lo, hi = center + np.quantile(perturb, [.025, .975], axis=0)
        active = se > 0
        critical = 0.0
        if simultaneous and np.any(active):
            critical = float(np.quantile(np.max(np.abs(perturb[:, active]) / se[active], axis=1), .95))
        output = []
        for j in range(len(center)):
            row = dict(mean=float(center[j]), se=float(se[j]), lo95=float(lo[j]), hi95=float(hi[j]))
            if simultaneous:
                row.update(simul_lo95=float(center[j] - critical * se[j]),
                           simul_hi95=float(center[j] + critical * se[j]), max_t_critical=critical,
                           zero_document_variance=not bool(active[j]))
            output.append(row)
        return output


def doc_ids(panel):
    return {k: [r["doc_id"] for r in panel["panels"][role]]
            for k, role in zip("ABC", ("gradient", "calibration", "test"))}


def contract_check(run, cfg, seed, step, panel):
    train, p = cfg["training"], cfg["probe"]
    key = panel["panel_id"]
    expected = dict(schema="long768_probe_v1", smoke=False, seed=seed, step=step, panel_id=key,
                    panel_sha256=cfg["panels"]["panel_file_sha256"][key + ".json"],
                    grid=p["step_grid"], rotations=p["rotation_seeds"], radial_steps=p["radial_steps"],
                    curvature_step=p["curvature_step"], microbatch=p["microbatch_sequences"],
                    fp32_tf32_disabled=True, torch=train["pytorch_version"],
                    cuda=train["cuda_runtime"], device=train["accelerator"], panels=panel["panel_fingerprint"])
    require(re.fullmatch("[0-9a-f]{64}", run["checkpoint"]) is not None, "Invalid checkpoint fingerprint")
    require(all(run.get(k) == v for k, v in expected.items()),
            f"Run contract differs from registered settings at {seed}/{step}/{key}")
    model = {**train["model"], "sequence_length": train["sequence_length"]}
    require(all(run["model"].get(k) == v for k, v in model.items()), "Probe model dimensions differ")


def checked_loss(values, n):
    import numpy as np
    v = np.asarray(values, dtype=np.float64)
    require(v.shape == (n,) and np.isfinite(v).all(), f"Expected {n} finite document losses")
    return v


def gains(base, losses, n):
    baseline = checked_loss(base, n)
    absolute = {name: baseline - checked_loss(losses[name]["loss"], n) for name in METHODS}
    for name in METHODS:
        if losses[name]["t"] == 0:
            require((absolute[name] == 0).all(), f"Zero step changed the loss for {name}")
    return {"G": absolute["two_block"] - absolute["polar"],
            "two_block_over_gradient": absolute["two_block"] - absolute["gradient"],
            **{k + "_over_zero": v for k, v in absolute.items()}}


def inspect_unit(u, cfg, panel, other, seed, step, matrix, run_hash):
    import numpy as np
    spec = cfg["probe"]
    require((u["seed"], u["step"], u["panel_id"], u["matrix"], u["identity"]) ==
            (seed, step, panel["panel_id"], matrix, run_hash), f"Layer identity at {seed}/{step}/{matrix}")
    docs = doc_ids(panel)
    require(all(u["docs"][k] == v for k, v in docs.items()), "Fit/calibration/evaluation panel mismatch")
    grid = spec["step_grid"]
    require(u["grid"] == grid and set(u["selection"]) == set(u["evaluated"]) == set(METHODS), "Grid or methods")
    require(0 <= u["restoration_max_ce_error"] <= 1e-6, "Weight restoration check failed")
    nb, nc = len(docs["B"]), len(docs["C"])
    base_b = checked_loss(u["base"]["B"], nb)
    choices = {}
    for name in METHODS:
        ev, sel = u["evaluated"][name], u["selection"][name]
        require(set(map(float, sel["losses"])) == set(grid), "Missing calibration grid point")
        # Use the same precise summation as the registered selection code, including tie order.
        calibration = {float(k): checked_loss(v, nb) for k, v in sel["losses"].items()}
        curve = {t: fmean(v) for t, v in calibration.items()}
        selected = min(grid, key=lambda t: (curve[t], t))
        require(sel["t"] == ev["t"] == selected and np.array_equal(calibration[0], base_b),
                "Selected step or calibration baseline differs")
        choices[name] = selected
    diag = gains(u["base"]["C"], u["evaluated"], nc)
    rs = {}
    for direction, t, rotation, identity, rotated in radial_costs(u):
        require(direction == "polar", "Nonpolar registered rotation")
        rs[t, rotation] = np.subtract(rotated, identity)
    required = set(itertools.product(spec["radial_steps"], ["perm1", "perm2"]))
    require(set(rs) == required and len(u["radial"]) == len(spec["radial_steps"]) * 3, "Missing rotation")
    t0 = cfg["analysis"]["co_primary_estimands"]["R"]["radial_step"]
    diag["R"] = (rs[t0, "perm1"] + rs[t0, "perm2"]) / 2
    off = None
    if step == cfg["training"]["primary_step"]:
        cross = u["cross"]
        require(cross["panel_id"] == other["panel_id"] and cross["docs"] == doc_ids(other)["C"]
                and set(cross["evaluated"]) == set(METHODS)
                and all(cross["evaluated"][k]["t"] == choices[k] for k in METHODS), "Crossed evaluation changed fit")
        require(0 <= cross["restoration_max_ce_error"] <= 1e-6, "Crossed restoration failed")
        off = gains(cross["base"], cross["evaluated"], len(cross["docs"]))
    else:
        require("cross" not in u, "Unexpected secondary evaluation outside final step")
    return diag, rs, choices, off


def matrix_table(bootstrap, values, panel, meta, simultaneous=False):
    import numpy as np
    keys = list(values)
    intervals = bootstrap.summarize({panel: np.column_stack(list(values.values()))}, simultaneous)
    return [{**meta, "contrast": k, **iv} for k, iv in zip(keys, intervals, strict=True)]


def result_rows(runs, cfg, panels, bootstrap):
    import numpy as np
    train, probe = cfg["training"], cfg["probe"]
    output = {k: [] for k in ("matrix_contrasts", "selection", "rotations", "crossed_evaluation",
                              "checkpoint_contrasts", "paired_stage_changes", "seed_dispersion", "cell_summary")}
    cells, cross_cells, checkpoints, init_hashes = {}, {}, {}, {}
    source_sets = set()
    final_baselines = {}
    registered_paths = set()
    for seed, step, pid in itertools.product(train["seeds"], train["checkpoint_steps"], panels):
        folder = runs / f"seed_{seed}" / f"step_{step:04d}" / pid
        registered_paths.add(folder)
        other = next(p for p in panels if p != pid)
        meta = {"seed": seed, "step": step, "panel": pid}
        run = read(folder / "run.json")
        identity = fingerprint(run)
        contract_check(run, cfg, seed, step, panels[pid])
        require(run["design_sha256"] == sha(CONFIG) and run["panel_files_sha256"] ==
                cfg["panels"]["panel_file_sha256"] and run["cross_panel_id"] ==
                (other if step == train["primary_step"] else None), f"Design/panels differ in {folder}")
        source_sets.add(tuple(run[k] for k in ("script_sha256", "measurement_sha256", "reference_sha256")))
        ck_path = runs.parent / "training" / f"seed_{seed}" / f"step_{step:04d}.json"
        ck = read(ck_path)
        require((ck["seed"], ck["step"], ck["tokens"], ck["method"], ck["checkpoint_sha256"],
                 ck["contract"], ck["design_sha256"]) ==
                (seed, step, step * train["tokens_per_update"], "muon", run["checkpoint"],
                 run["training_contract"], run["design_sha256"]), f"Snapshot receipt mismatch {ck_path}")
        checkpoints[seed, step] = run["checkpoint"]
        require(init_hashes.setdefault(seed, ck["initial_sha256"]) == ck["initial_sha256"],
                "Initialization changed along trajectory")
        receipt = read(folder / "receipt.json")
        names = probe["matrix_names"]
        require((receipt["seed"], receipt["step"], receipt["panel_id"], receipt["identity"]) ==
                (seed, step, pid, identity) and set(receipt["layer_file_sha256"]) == set(names),
                f"Cell receipt differs from contract: {folder}")
        require({x.stem for x in (folder / "layers").glob("*.json")} == set(names), f"Unexpected layers in {folder}")
        radial = {}
        arrays, crosses, choices = [], [], []
        for name in names:
            path = folder / "layers" / (name + ".json")
            digest = sha(path)
            require(digest == receipt["layer_file_sha256"][name], f"Layer file failed receipt check: {path}")
            unit = read(path)
            row_hash = unit.pop("record_sha256")
            require(row_hash == fingerprint(unit), f"Corrupt record: {path}")
            diag, orient, selection, cross = inspect_unit(
                unit, cfg, panels[pid], panels[other], seed, step, name, identity)
            arrays.append(diag)
            choices.append(selection)
            full_meta = {**meta, "matrix": name}
            output["matrix_contrasts"].extend(matrix_table(bootstrap, diag, pid, full_meta))
            output["selection"].extend({**full_meta, "method": method, "t": selected,
                                        "linear_gain": unit["evaluated"][method]["linear_gain"],
                                        "quadratic_gain": unit["evaluated"][method]["quadratic_gain"],
                                        "restore_error": unit["restoration_max_ce_error"]}
                                       for method, selected in selection.items())
            for (t, rotation), vector in orient.items():
                radial[name, t, rotation] = vector
            if cross is not None:
                # At this checkpoint both independently frozen fits score the
                # exact same unchanged weights on each evaluation document.
                for evaluated_pid, baseline in ((pid, unit["base"]["C"]), (other, unit["cross"]["base"])):
                    require(final_baselines.setdefault((seed, name, evaluated_pid), baseline) == baseline,
                            "Endpoint diagonal and off-diagonal zero-step losses differ")
                crosses.append(cross)
                for eval_panel, values in ((pid, diag), (other, cross)):
                    vals = {k: v for k, v in values.items() if k != "R"}
                    output["crossed_evaluation"].extend(matrix_table(
                        bootstrap, vals, eval_panel, {**full_meta, "eval_panel": eval_panel}))
        intervals = bootstrap.summarize({pid: np.column_stack(list(radial.values()))}, True)
        for (matrix, t, rotation), row in zip(radial, intervals, strict=True):
            output["rotations"].append({**meta, "matrix": matrix, "t": t, "rotation": rotation, **row})
        average = {k: np.mean([a[k] for a in arrays], axis=0) for k in arrays[0]}
        output["cell_summary"].append({**meta, "n_both_zero": sum(x["polar"] == x["two_block"] == 0 for x in choices),
                                       "n_zero": sum(t == 0 for x in choices for t in x.values()),
                                       "n_upper": sum(t == max(probe["step_grid"]) for x in choices for t in x.values()),
                                       "rotation_bands_negative": sum(iv["simul_hi95"] < 0 for iv in intervals),
                                       "rotation_bands_positive": sum(iv["simul_lo95"] > 0 for iv in intervals)})
        cells[seed, step, pid] = average
        if crosses:
            cross_cells[seed, pid] = {k: np.mean([a[k] for a in crosses], axis=0) for k in crosses[0]}
    require({p.parent for p in runs.rglob("run.json")} == registered_paths, "Unexpected probe cell under --runs")
    require(len(source_sets) == 1 and len(set(checkpoints.values())) == len(checkpoints)
            and len(set(init_hashes.values())) == len(train["seeds"]), "Source, checkpoint or initialization identity mismatch")
    for seed, fit in itertools.product(train["seeds"], panels):
        other = next(p for p in panels if p != fit)
        for eval_panel, values in ((other, cross_cells[seed, fit]), (fit, cells[seed, train["primary_step"], fit])):
            output["crossed_evaluation"].extend(matrix_table(bootstrap, {k:v for k,v in values.items() if k != "R"},
                eval_panel, dict(seed=seed, step=train["primary_step"], panel=fit, matrix="mean", eval_panel=eval_panel)))
    endpoints = register_summaries(cells, cfg, panels, bootstrap, output)
    return output, endpoints


def register_summaries(cells, cfg, panels, bootstrap, output):
    import numpy as np
    train = cfg["training"]
    keys = list(next(iter(cells.values())))
    full = {}
    for step in train["checkpoint_steps"]:
        individual = {}
        for seed in [*train["seeds"], "all_fixed"]:
            include = train["seeds"] if seed == "all_fixed" else [seed]
            by_panel = {p: np.column_stack([np.mean([cells[s, step, p][k] for s in include], axis=0)
                                            for k in keys]) for p in panels}
            full[seed, step] = by_panel
            for label in [*panels, "both"]:
                values = by_panel if label == "both" else {label: by_panel[label]}
                ivs = bootstrap.summarize(values)
                output["checkpoint_contrasts"].extend(
                    {"seed": seed, "step": step, "panel": label, "contrast": k, **v}
                    for k, v in zip(keys, ivs, strict=True))
                if label == "both" and seed != "all_fixed":
                    individual[seed] = [iv["mean"] for iv in ivs]
        for j, k in enumerate(keys):
            points = [individual[s][j] for s in train["seeds"]]
            output["seed_dispersion"].append(dict(step=step, contrast=k, mean=fmean(points), minimum=min(points),
                                                  maximum=max(points), sample_sd=stdev(points)))
    for seed in [*train["seeds"], "all_fixed"]:
        for a, b in itertools.combinations(train["checkpoint_steps"], 2):
            delta = {p: full[seed, b][p] - full[seed, a][p] for p in panels}
            output["paired_stage_changes"].extend(
                {"seed": seed, "from_step": a, "to_step": b, "contrast": k, **iv}
                for k, iv in zip(keys, bootstrap.summarize(delta), strict=True))
    target = ["G", "R"]
    primary = {p: mat[:, [keys.index(k) for k in target]]
               for p, mat in full["all_fixed", train["primary_step"]].items()}
    ivs = bootstrap.summarize(primary, simultaneous=True)
    return {"stage": train["primary_step"], "co_primary": dict(zip(target, ivs)),
            "interval_units": "nats per predicted token", "scope": cfg["analysis"]["inference_scope"],
            "n_training_seeds": len(train["seeds"]), "within_panel_draws": cfg["analysis"]["bootstrap"]["replicates"],
            "rotation_band_family": "36 rotations x amplitudes x matrices per fixed seed, stage and panel"}


def publish(destination, tables, endpoint):
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=destination.parent, prefix=".long768-analysis-") as temporary:
        stage = Path(temporary) / "result"
        stage.mkdir()
        for name, rows in tables.items():
            with (stage / (name + ".csv")).open("w", encoding="utf-8", newline="") as f:
                writer = csv.DictWriter(f, fieldnames=list(rows[0]))
                writer.writeheader()
                writer.writerows(rows)
        (stage / "summary.json").write_text(json.dumps(endpoint, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        if destination.exists():
            for p in stage.iterdir():
                require(sha(p) == sha(destination / p.name), f"Existing output differs: {p.name}")
        else:
            os.rename(stage, destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="Result directory for eight CSVs and summary.json")
    parser.add_argument("--runs", type=Path, default=DATA / "runs",
                        help="Measurement runs with matching checkpoint receipts in the sibling training directory")
    args = parser.parse_args()
    cfg, panels = read(CONFIG), read(DATA / "document-panels.json")
    require(list(panels) == cfg["panels"]["ids"], "Expected the registered panel order")
    all_ids = []
    for panel in panels.values():
        ids = doc_ids(panel)
        expected = cfg["panels"]["documents_per_panel"]
        require([len(ids[k]) for k in "ABC"] == [expected[k] for k in ("gradient", "calibration", "evaluation")],
                "Unexpected A/B/C document counts")
        all_ids.extend(i for group in ids.values() for i in group)
    require(len(all_ids) == len(set(all_ids)) == cfg["panels"]["unique_documents"], "Reused document identifier")
    boot = PairedBootstrap(panels, cfg["panels"]["documents_per_panel"]["evaluation"], cfg["analysis"]["bootstrap"])
    tables, endpoint = result_rows(args.runs.resolve(), cfg, panels, boot)
    publish(args.output.resolve(), tables, endpoint)
    print(json.dumps(endpoint, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
