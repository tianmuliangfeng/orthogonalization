"""Check and summarize the second derivatives and extended calibration grid."""
import argparse
import json
from pathlib import Path

import numpy as np

from verify import (validate, weights, contrasts, require, SEED, DOCS, REPS,
                    MATRICES, NAMES, METHODS, array)


def summarize(folder):
    finite = json.loads((folder / "measurements.json").read_text(encoding="utf8"))
    validate(finite)
    info = json.loads((folder / "derivatives.json").read_text(encoding="utf8"))
    for key in ("files", "model", "dataset", "seed", "ratio", "reps", "ids", "complete"):
        require(info[key] == finite[key], "Inconsistent sources or design")
    require(len(info["rows"]) == 4 and info["derivative_order"] == 2, "Incomplete derivatives")
    ts = [0.] + [.00015625*2**j for j in range(14)]
    steps = {}
    for name, r, ref in zip(NAMES, info["rows"], finite["rows"]):
        for key in ("layer", "kind", "seed", "masses", "B", "C"):
            require(r[key] == ref[key], f"Mismatch in {key} for {name}")
        require(len(r["pairs"]) == REPS, "Incomplete pairs")
        for a, b in zip(r["pairs"], ref["pairs"]):
            require(a["gram"] == b["gram"], "Perturbation mismatch")
            array(a["q"], (2, DOCS), positive=False)
        array(r["polar"], (2, DOCS), positive=False)
        steps[name] = {}
        for k in METHODS:
            f, g = r["gains"][k], ref["gains"][k]
            require(g["scale"] == f["scale"] and f["grid"] == ts, "Changed directions")
            require(f["calibration"][:10] == g["calibration"], "Initial grid values disagree")
            require(ts[int(np.argmin(array(f["calibration"], (15,))))] == f["t"], "Wrong amplitude")
            array(f["loss"], (DOCS,))
            steps[name][k] = f["t"]
    boundary = json.loads((folder / "boundary.json").read_text(encoding="utf8"))
    for key in ("files","ids","model","dataset","complete","seed"):
        require(info[key] == boundary[key], "Different data in the boundary check")
    longest = [0.] + [.00015625*2**j for j in range(17)]
    require(boundary["grid_max"]==longest[-1] and len(boundary["rows"])==4, "Wrong last grid")
    forward = boundary["forward_check"]
    require(max(abs(x-y) for x,y in zip(forward["ref"],forward["own"]))==forward["max_loss_diff"]
            and forward["max_loss_diff"]<1e-6, "Check baseline computation")
    for row,ref in zip(boundary["rows"],info["rows"]):
        for key in ("layer","kind","masses","B","C"):
            require(row[key]==ref[key],"Different baseline or spectrum")
        for method in METHODS:
            z = row["gains"][method]
            prior = ref["gains"][method]
            i = int(np.argmin(array(z["calibration"], (18,))))
            require(z["grid"]==longest and i not in (0,17) and longest[i]==z["t"], "Step check failed")
            require(z["calibration"][:15]==prior["calibration"] and z["scale"]==prior["scale"],
                    "Different grid calibration")
            require(z["t"]==prior["t"] and z["loss"]==prior["loss"], "Upper range changed outcome")
    rows = info["rows"]
    rng = np.random.default_rng(SEED)
    docs = weights(rng, DOCS)
    reps = [weights(rng, REPS) for _ in MATRICES]
    q = np.asarray([[p["q"] for p in r["pairs"]] for r in rows])
    pol = np.asarray([r["polar"] for r in rows])
    swap = q[:,:,0,:] - q[:,:,1,:]
    polar = pol[:,1,:] - pol[:,0,:]
    scaled = .5 * .01**2 * 1e6
    out = dict(units="micro-nats per token, derivatives scaled by 0.01^2 / 2",
               steps=steps, block=contrasts(scaled * swap, docs, reps),
               permuted_minus_polar=contrasts(scaled * polar, docs))
    c = np.asarray([r["C"] for r in rows])
    gains = {k: 1e6*(c - np.asarray([r["gains"][k]["loss"] for r in rows])) for k in METHODS}
    out["gains"] = {k: contrasts(v,docs) for k,v in gains.items()}
    out["loss"] = {f"{l}_minus_{r}": contrasts(gains[r]-gains[l],docs)
                   for l,r in (("polar","two"),("polar","raw"),("raw","two"))}
    for t in finite["steps"]:
        raw = np.asarray([[p["costs"][str(t)] for p in r["pairs"]] for r in finite["rows"]])
        diff = (raw[:,:,0].mean(axis=2)-raw[:,:,1].mean(axis=2))*1e6
        out[f"finite_minus_local_{t}"] = contrasts(diff - 5e5*t*t*swap, docs, reps)
    out["boundary_check"] = {"reference":forward,"final_grid":longest,
                              "selections_unchanged":True,"at_final_cap":0}
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder", type=Path, default=Path(__file__).resolve().parent)
    print(json.dumps(summarize(parser.parse_args().folder), indent=2, allow_nan=False))
