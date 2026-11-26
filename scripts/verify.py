#!/usr/bin/env python3
"""Compile every project module from source and query Lean for its actual axiom dependencies."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
TRUST = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|unsafe|opaque|sorryAx|native_decide)\b|debug\.skipKernelTC")
DECL = re.compile(r"^(?:@\[[^\n]*?\]\s*)?(?:(private|protected)\s+)?(?:theorem|lemma)\s+([\w'.]+)")
MODULES = [ROOT / "MuonOutlier.lean", *sorted((ROOT / "MuonOutlier").glob("*.lean"))]


def declarations(source):
    scope = []
    for line in source.splitlines():
        if m := re.match(r"^namespace ([\w.]+)\s*$", line):
            scope.append(m[1])
        elif re.match(r"^(?:noncomputable )?section(?:\s+\w+)?\s*$", line):
            scope.append("")
        elif re.match(r"^end(?:\s+[\w.]+)?\s*$", line):
            scope.pop()
        elif m := DECL.match(line):
            yield ".".join([*(s for s in scope if s), m[2]])
    if scope:
        raise RuntimeError(f"Unclosed namespaces or sections: {scope}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--report", type=Path)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    compiler = shutil.which(args.lean)
    if not compiler:
        raise SystemExit("Set up the pinned Lean toolchain and run lake env python scripts/verify.py")
    report = []
    dependencies = []
    def record(message):
        print(message, flush=True)
        report.append(message)
    def run(argv, cwd, env):
        for attempt in range(5):
            proc = subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            # On Windows, concurrent Lean processes can exhaust the system's
            # commit limit while mapping shared library data. Retry only these
            # loader failures. A proof error always fails the build.
            transient = ("failed to read file" in proc.stdout and ".olean" in proc.stdout
                         or "bad_alloc" in proc.stdout or "out of memory" in proc.stdout.lower())
            if proc.returncode == 0 or not transient or attempt == 4:
                break
            print(f"Retrying Lean after a loader failure ({attempt + 1}/4): {argv[-1]}",
                  file=sys.stderr, flush=True)
            time.sleep(4 * (attempt + 1))
        if proc.returncode:
            raise SystemExit(f"Compiler exited {proc.returncode}\n{proc.stdout}")
        return proc.stdout
    external = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    # Exclude the package's ordinary build directory. All home imports are ordered below.
    local = (ROOT / ".lake/build/lib/lean").resolve()
    external = [p for p in external if Path(p) != local]
    version = run([compiler, "--version"], ROOT, os.environ).strip()
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1].removeprefix("v")
    if "version " + toolchain + "," not in version and "version " + toolchain + " (" not in version:
        raise SystemExit(f"Expected {toolchain}, found {version}")
    record(version)
    pending = {}
    for path in MODULES:
        rel = path.relative_to(ROOT)
        raw = path.read_bytes()
        source = raw.decode("utf-8-sig")
        if FORBIDDEN.search(source):
            raise SystemExit(f"Disallowed proof construct in {rel}: {FORBIDDEN.search(source)[0]}")
        mod = ".".join(rel.with_suffix("").parts)
        names = list(declarations(source))
        deps = set(re.findall(r"^import (MuonOutlier[\w.]*)\s*$", source, re.M))
        pending[mod] = (rel, raw, source, names, deps)
    record("Project Lean source scan: zero disallowed constructs.")
    inputs = {ROOT / rel: raw for rel, raw, _, _, _ in pending.values()}
    checked = set()
    total = 0
    with tempfile.TemporaryDirectory(prefix="muon-lean-audit-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *external]))
        def compile_one(item):
            mod, (rel, raw, source, names, deps) = item
            dst = work / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(raw)
            # Inspection commands do not introduce declarations. Running them in
            # the defining module permits inspection of private local helpers.
            with dst.open("a", encoding="utf-8") as out:
                for n in names:
                    out.write(f"\n#check {n}\n#print axioms {n}\n")
                    out.write("run_cmd do\n")
                    out.write(f"  let info ← Lean.getConstInfo ``{n}\n")
                    out.write('  let some proof := info.value? true | throwError "Missing theorem body"\n')
                    out.write("  let names := (info.type.getUsedConstants ++ proof.getUsedConstants).toList.eraseDups.map toString\n")
                    out.write(f'  Lean.logInfo ("DIRECT {n} | " ++ String.intercalate ", " names.mergeSort)\n')
            output = run([compiler, "-j1", "-o", str(dst.with_suffix(".olean")), str(rel)], work, env)
            rows = re.findall(r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
            if len(rows) != len(names):
                raise SystemExit(f"{mod}: expected {len(names)} axiom reports, found {len(rows)}")
            for row in rows:
                bad = {v.strip() for v in row.split(",") if v.strip()} - TRUST
                if bad:
                    raise SystemExit(f"Unexpected axiom dependencies: {bad}")
            return mod, f"COMPILED {rel.as_posix()} exit=0", output, len(names)
        with ThreadPoolExecutor(max_workers=args.jobs) as executor:
            while pending:
                ready = [k for k, v in pending.items() if v[-1] <= checked]
                if not ready:
                    raise SystemExit(f"Cycle or missing imports: {list(pending)}")
                batch = [(k, pending.pop(k)) for k in ready]
                for mod, header, output, count in executor.map(compile_one, batch):
                    record(header)
                    constants = [s for s in output.splitlines() if s.startswith("DIRECT ")]
                    if len(constants) != count:
                        raise SystemExit(f"{mod}: incomplete direct dependency audit")
                    dependencies.extend(constants)
                    body = "\n".join(s for s in output.splitlines() if not s.startswith("DIRECT "))
                    if body.strip():
                        record(body.rstrip())
                    total += count
                    checked.add(mod)
    current = {ROOT / "MuonOutlier.lean", *(ROOT / "MuonOutlier").glob("*.lean")}
    if current != set(inputs) or any(path.read_bytes() != raw for path, raw in inputs.items()):
        raise SystemExit("Proof sources changed during verification. Repeat against a fixed snapshot.")
    record(f"PASS {len(checked)} modules, {total} theorem/lemma declarations; zero unapproved axioms.")
    if args.report:
        args.report.write_text("\n".join(report) + "\n", encoding="utf-8")
        args.report.with_name("dependencies.txt").write_text("\n".join(dependencies) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
