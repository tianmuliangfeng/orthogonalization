"""Recompute all published main-study and pilot output tables on CPU."""
import csv
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"


def compare(actual, expected, at):
    if isinstance(expected, dict):
        if actual.keys() != expected.keys():
            raise ValueError(f"Unexpected fields in {at}")
        for key, val in expected.items():
            compare(actual[key], val, f"{at}.{key}")
    elif isinstance(expected, list):
        for index, (a, b) in enumerate(zip(actual, expected, strict=True)):
            compare(a, b, f"{at}[{index}]")
    elif actual != expected:
        # BLAS and NumPy can differ at the final few floating-point bits.
        try:
            close = math.isclose(float(actual), float(expected), rel_tol=1e-10, abs_tol=1e-14)
        except (ValueError, TypeError):
            close = False
        if not close:
            raise ValueError(f"{at}: computed {actual!r}, expected {expected!r}")


def verify_tables(actual, expected):
    files = {f.name for f in expected.iterdir() if f.suffix in {".csv", ".json"}}
    if {f.name for f in actual.iterdir()} != files:
        raise ValueError(f"Incomplete table set for {expected.name}")
    for name in sorted(files):
        if name.endswith(".csv"):
            with (actual/name).open(encoding="utf8", newline="") as a, (expected/name).open(encoding="utf8", newline="") as b:
                compare(list(csv.reader(a)), list(csv.reader(b)), name)
        else:
            compare(json.loads((actual/name).read_text(encoding="utf8")),
                    json.loads((expected/name).read_text(encoding="utf8")), name)
    print(f"{expected.name}: {len(files)} output files reproduced")


def run(script, *args):
    env = {**os.environ, "OPENBLAS_NUM_THREADS": "1", "MKL_NUM_THREADS": "1"}
    return subprocess.check_output([sys.executable, "-B", str(HERE/script), *map(str, args)],
                                   env=env, text=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        run("analyze_main.py", "--output", work/"main-study")
        verify_tables(work/"main-study", DATA/"main-study")
        for grid in ("primary", "small-steps"):
            run("analyze_pilot.py", "--input", DATA/"pilot"/grid, "--output", work/grid,
                "--expect-seeds", 20261121, 20261122, 20261123, "--expect-matrices", 6)
            verify_tables(work/grid, DATA/"pilot"/"tables"/grid)
    summary = run("endpoint_diagnostics.py", DATA/"measurements"/"runs")
    expected = (HERE/"endpoint-diagnostics.txt").read_text(encoding="utf8")
    if summary.strip().splitlines() != expected.strip().splitlines():
        raise ValueError("Endpoint diagnostic values differ from the reference output")
    print("All 36 final-step fits reproduce the loss decomposition and rotation diagnostics.")


if __name__ == "__main__":
    main()
