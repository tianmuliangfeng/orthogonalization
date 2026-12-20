"""Check pilot controls against the stored checkpoint and panel identities."""
import json
import math
from pathlib import Path
from statistics import fmean

from analyze import SEEDS, METHODS, analyze

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def check(row, seed, panels):
    if (row["seed"], row["step"], row["amplitude"], row["h"], row["cap"], row["context"],
        row["rotation_seeds"], row["restored"]) != (seed, 192, .01, .0025, .04, 128, [104729, 130363], True):
        raise ValueError("Unexpected design or failed restoration")
    old = read(DATA / f"pilot/primary/seed_{seed}/run.json")
    if row["checkpoint_sha256"] != old["checkpoint"] or row["panel"] != panels["panel_fingerprint"]:
        raise ValueError("Wrong model or document panel")
    for k, name in zip("ABC", ["gradient", "calibration", "test"]):
        if row["docs"][k] != [r["doc_id"] for r in panels["panels"][name]][:16]:
            raise ValueError("Wrong document ID or order")
    if set(row["matrices"]) != {"k", "v", "up", "gate"}:
        raise ValueError("Missing matrix")
    for name, m in row["matrices"].items():
        keys = {"identity", "global1", "global2"}
        if name in ("k", "v"):
            keys.update(["within1", "within2"])
        if (set(m["rotations"]) != keys or len(m["gram_errors"]) != len(keys) - 1
                or not all(0 <= v <= 1e-12 for v in m["gram_errors"])):
            raise ValueError("Inconsistent rotation record")
        if name in ("up", "gate"):
            continue
        baseline = row["base"]["B"]
        for source in ("gradient", "nesterov"):
            for method in METHODS:
                f = m["fits"][source][method]
                if abs(f["rms_ratio"] - 1.) > 1e-11 or f["scale"] <= 0:
                    raise ValueError("RMS normalization mismatch")
                plus, minus, center = map(fmean, (f["plus"], f["minus"], baseline))
                h, limit = row["h"], row["cap"]
                b = (plus - minus) / (2 * h)
                c = (plus + minus - 2 * center) / h**2
                u = max(0., min(limit, b/c)) if c > 0 else (limit if b > c * limit / 2 else 0.)
                if not math.isclose(u, f["trial"], abs_tol=1e-14):
                    raise ValueError("Quadratic proposal mismatch")
                t = u if fmean(f["validation"]) < center else 0.
                if t != f["t"] or (t == 0 and f["loss"] != row["base"]["C"]):
                    raise ValueError("Calibration acceptance mismatch")


if __name__ == "__main__":
    panel = read(DATA / "measurements/document-panels.json")["panel_2"]
    rows = [read(HERE / f"records/seed_{s}.json") for s in SEEDS]
    for r, s in zip(rows, SEEDS):
        check(r, s, panel)
    print(json.dumps(analyze(rows), indent=2, allow_nan=False))
