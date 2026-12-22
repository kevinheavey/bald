#!/usr/bin/env python3
"""Compile a fresh extractor input per edit and require a precise failed theorem."""

import argparse
import csv
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "verification/aeneas"
AXIOMS = re.compile(r"(?:does not depend on any axioms|depends on axioms: \[propext(?:, (?:Classical\.choice, )?Quot\.sound)?\])")


def catalog(path, expected, source):
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    if [row.get("case") for row in rows] != expected or len(set(expected)) != len(expected) or not expected:
        raise ValueError(f"missing, duplicate or unexpected cases in {path}")
    for row in rows:
        if (set(row) != {"case", "before", "after", "clean", "mutant", "proof", "target"}
                or not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]
                or source.count(row["before"]) != 1):
            raise ValueError(f"invalid or ambiguous mutation {row}")
    return rows


def dependencies(target, modules):
    """Recompile all local ancestors against the mutant, without any baseline oleans."""
    needed = set()
    todo = [target]
    while todo:
        mod = todo.pop()
        text = (SRC / f"{mod}.lean").read_text()
        for imp in re.findall(r"^import\s+(\w+)", text, re.M):
            if imp in modules and imp not in needed:
                needed.add(imp)
                todo.append(imp)
    return [mod for mod in modules if mod in needed]


def check(args, mode, source, edits, out, change=None):
    name = change["case"] if change else "Baseline"
    cwd = out / mode / name
    cwd.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=f"{cwd}:{args.libs}")
    lean = [args.lean, "-DwarningAsError=true"]

    def run(*cmd):
        subprocess.run(cmd, check=True, cwd=cwd, env=env)

    if change:
        source = source.replace(change["before"], change["after"])
    stem = args.crate
    (cwd / f"{stem}.rs").write_text(source)
    run(args.fork / "charon/bin/charon", "rustc", "--preset=aeneas", "--sysroot", "default",
        "--no-doc-comments", "--dest-file", f"{cwd}/{stem}.llbc", "--", "--crate-name", stem,
        "--crate-type", "lib", "--edition", "2024", "-C", f"overflow-checks={mode}", "-A", "dead_code", f"{stem}.rs")
    run(args.fork / "bin/aeneas", "-backend", "lean", "-sequential", "-filter-trait-methods",
        "-checks", "-all-computable", "-abort-on-error", "-no-progress-bar", f"{stem}.llbc")
    module = stem.capitalize()
    generated = (cwd / f"{module}.lean").read_text()
    if re.search(r"^(?:axiom|opaque|noncomputable)\b|\bsorry\b", generated, re.M):
        raise ValueError(f"unexpected external in {module} ({name})")
    run(*lean, "-o", f"{module}.olean", f"{module}.lean")

    cases = (SRC / f"{args.observations}.lean").read_text() + f"\nopen {args.open}\n"
    if change:
        cases += f"#guard {name} == {change['mutant']} && {name} != {change['clean']}\n"
    else:
        cases += "".join(f"#guard {row['case']} == {row['clean']}\n" for row in edits)
    (cwd / "Observe.lean").write_text(cases)
    run(*lean, "Observe.lean")

    mods = dependencies(change["proof"], args.modules) if change else args.modules
    for mod in mods:
        shutil.copy(SRC / f"{mod}.lean", cwd)
    if mods:
        run(sys.executable, ROOT / "scripts/aeneas-lean-parallel.py", "--lean", args.lean,
            "--jobs", "2", "--log", "audit.log", "--flag=-DwarningAsError=true", *mods)
    if not change:
        report = (cwd / "audit.log").read_text().splitlines()
        for theorem in args.theorems:
            prefix = f"'{args.namespace}.{theorem}' "
            lines = [line[len(prefix):] for line in report if line.startswith(prefix)]
            if len(lines) != 1 or not AXIOMS.fullmatch(lines[0]):
                raise ValueError(f"missing or unexpected axiom report for {prefix} ({mode}): {lines}")
        return
    proof, target = change["proof"], change["target"]
    filename = f"{proof}.lean"
    path = cwd / filename
    shutil.copy(SRC / filename, path)
    lines = path.read_text().splitlines()
    start, = (i for i, line in enumerate(lines) if line.startswith(f"theorem {target} "))
    end = next((i for i in range(start, len(lines)) if not lines[i].strip()), len(lines))
    rejected = subprocess.run([*lean, filename], cwd=cwd, env=env, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = re.findall(rf"^{re.escape(filename)}:(\d+):\d+: error", rejected.stdout, re.M)
    if rejected.returncode <= 0 or not any(start < int(n) <= end for n in errors):
        raise ValueError(f"expected {name} to invalidate {proof}.{target}\n{rejected.stdout}")
    print(f"Rejected {name} in {proof}.{target} (overflow-checks={mode})", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("fork", "catalog", "source"):
        parser.add_argument(f"--{field}", required=True, type=Path)
    for field in ("lean", "libs", "crate", "namespace", "observations", "open"):
        parser.add_argument(f"--{field}", required=True)
    for field in ("modules", "theorems", "cases"):
        parser.add_argument(f"--{field}", required=True, nargs="+")
    args = parser.parse_args()
    source = args.source.read_text()
    rows = catalog(args.catalog, args.cases, source)
    if not all(row["proof"] in args.modules for row in rows):
        raise ValueError("mutation target outside the checked modules")
    with tempfile.TemporaryDirectory() as temp:
        def run(case):
            check(args, case[0], source, rows, Path(temp), *case[1:])

        modes = ["yes", "no"]
        # Each case has a private directory. Four at once fill a CI runner, but
        # each baseline already compiles its proofs with several workers.
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(run, [(mode,) for mode in modes]))
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(run, [(mode, edit) for edit in rows for mode in modes]))


if __name__ == "__main__":
    main()
