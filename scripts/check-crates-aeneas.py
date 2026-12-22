#!/usr/bin/env python3
"""Prove properties of small workspace crates on fresh Aeneas translations.

Usage: scripts/check-crates-aeneas.py PATH_TO_BUILT_AENEAS_FORK [CRATE...]

scripts/crates-aeneas.toml lists each crate's extraction roots and Lean
modules. Charon reads the crates through Cargo, so the source is the shipped
one, in two builds: with overflow checks and debug assertions, and with
neither. Each edit in scripts/crates-aeneas-mutations.tsv is applied to a
copy of its crate, must change the named observation as predicted and must
leave the named theorem without a proof.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "verification/aeneas"
CATALOG = ROOT / "scripts/crates-aeneas.toml"
MUTATIONS = ROOT / "scripts/crates-aeneas-mutations.tsv"
FIELDS = ["case", "crate", "file", "before", "after", "clean", "mutant", "module", "theorem"]
TOOLCHAIN = "nightly-2026-11-25"
AXIOMS = re.compile(r"(?:does not depend on any axioms|depends on axioms: "
                    r"\[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:Classical\.choice|Quot\.sound))*\])")
FORBIDDEN = re.compile(r"(?:^|\s)(?:axiom|opaque|sorry|admit|native_decide|bv_decide)\b", re.M)


def catalog():
    crates = tomllib.loads(CATALOG.read_text())
    with MUTATIONS.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        rows = list(reader)
    if reader.fieldnames != FIELDS or len({row["case"] for row in rows}) != len(rows):
        raise ValueError(f"unexpected columns or duplicate cases in {MUTATIONS.name}")
    for name, crate in crates.items():
        if set(crate) - {"include", "exclude", "types"} != {"roots", "cases", "modules"}:
            raise ValueError(f"unexpected keys for {name}")
        if not any(row["crate"] == name for row in rows):
            raise ValueError(f"no mutation for {name}")
        for module, theorems in crate["modules"].items():
            lines = (SRC / f"{module}.lean").read_text().splitlines()
            for theorem in theorems:
                if f"#print axioms {theorem}" not in lines or not any(
                        re.match(rf"theorem {re.escape(theorem)}(?:\s|$)", line) for line in lines):
                    raise ValueError(f"{module}.{theorem} is missing or unaudited")
    for row in rows:
        source = (ROOT / "crates" / f"bald-{row['crate']}" / row["file"]).read_text()
        theorems = crates[row["crate"]]["modules"].get(row["module"], [])
        if (not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]
                or source.count(row["before"]) != 1 or row["theorem"] not in theorems):
            raise ValueError(f"invalid, stale or ambiguous mutation {row['case']}")
    return crates, rows


def generated_name(crate):
    return "".join(part.capitalize() for part in crate.split("-"))


def dependencies(target, modules):
    needed, todo = set(), [target]
    while todo:
        text = (SRC / f"{todo.pop()}.lean").read_text()
        for name in re.findall(r"^import\s+(\w+)", text, re.M):
            if name in modules and name not in needed:
                needed.add(name)
                todo.append(name)
    return [name for name in modules if name in needed]


def bind_types(path, types):
    """Make undeclared foreign types arbitrary parameters of the translation."""
    if not types:
        return
    text = path.read_text()
    fields = []
    for i, name in enumerate(types):
        axiom = f"\naxiom {name} : Type\n"
        if text.count(axiom) != 1:
            raise ValueError(f"expected one undeclared type {name} in {path.name}")
        text = text.replace(axiom, f"\nabbrev {name} := Foreign.type{i}\n")
        fields.append(f"  type{i} : Type\n")
    parameters = ("class Foreign (model : outParam Type) where\n" + "".join(fields)
                  + "variable {σ : Type} [Foreign σ]\n")
    text, count = re.subn(r"^namespace .*\n", lambda match: match[0] + parameters, text, count=1, flags=re.M)
    if count != 1:
        raise ValueError(f"no namespace in {path.name}")
    path.write_text(text)


class Mode:
    """One overflow setting, with its own view of the workspace and Cargo cache."""

    def __init__(self, checks, tools, out):
        self.checks, self.tools = checks, tools
        self.out = out / ("checked" if checks else "unchecked")
        self.tree = self.out / "tree"
        (self.tree / "crates").mkdir(parents=True)
        # Cargo joins these paths without resolving them. Only a crate
        # under mutation is a real copy.
        for entry in ROOT.iterdir():
            if entry.name not in {"crates", "target", ".git"}:
                (self.tree / entry.name).symlink_to(entry)
        for entry in (ROOT / "crates").iterdir():
            (self.tree / "crates" / entry.name).symlink_to(entry)
        base = Path(tools["cargo_target"]) if tools["cargo_target"] else self.out
        flag = str(checks).lower()
        self.env = dict(
            os.environ, RUSTUP_TOOLCHAIN=TOOLCHAIN, RUSTFLAGS="-Zalways-encode-mir -Zno-codegen",
            CARGO_TARGET_DIR=str(base / f"cargo-{flag}"), CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0",
            CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag,
        )
        self.env.pop("CARGO_ENCODED_RUSTFLAGS", None)

    def run(self, cwd, *cmd, **env):
        done = subprocess.run([str(part) for part in cmd], cwd=cwd, env={**self.env, **env}, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if done.returncode:
            raise ValueError(f"{Path(cmd[0]).name} failed in {cwd}\n{done.stdout}")
        return done.stdout

    def translate(self, name, crate, cwd):
        cwd.mkdir(parents=True)
        stem = name.replace("-", "_")
        flags = [part for root in crate["roots"] for part in ("--start-from", root)]
        flags += [part for path in crate.get("include", []) for part in ("--include", path)]
        flags += [part for path in crate.get("exclude", []) for part in ("--exclude", path)]
        # Charon turns array indexing into calls only if one impl indexes slices.
        # A crate that does index with bald_id::id_indexes! fails as external.
        flags += [part for trait in ("Index", "IndexMut") for part in (
            "--exclude", f"bald_layout_merge_types::{{impl core::ops::index::{trait}<_> for _}}")]
        self.run(self.tree, self.tools["charon"], "cargo", "--preset=aeneas", "--sysroot", "default",
                 "--no-doc-comments", *flags, "--dest-file", cwd / f"{stem}.llbc", "--", "--locked",
                 "-p", f"bald-{name}", "--lib", "--no-default-features")
        self.run(cwd, self.tools["aeneas"], "-backend", "lean", "-all-computable", "-no-progress-bar",
                 "-sequential", "-abort-on-error", "-strict-joins", "-filter-trait-methods", "-dest", ".", f"{stem}.llbc")
        module = generated_name(name)
        bind_types(cwd / f"{module}.lean", crate.get("types", []))
        if FORBIDDEN.search((cwd / f"{module}.lean").read_text()):
            raise ValueError(f"unexpected external definition in {module}")
        self.lean(cwd, module)

    def lean(self, cwd, module, output=True):
        extra = ["-o", f"{module}.olean"] if output else []
        return self.run(cwd, self.tools["lean"], "-DwarningAsError=true", *extra, f"{module}.lean",
                        LEAN_PATH=f"{cwd}:{self.tools['libs']}")

    def prove(self, cwd, modules):
        report = ""
        for module in modules:
            text = (SRC / f"{module}.lean").read_text()
            if FORBIDDEN.search(text):
                raise ValueError(f"unexpected declaration in {module}")
            (cwd / f"{module}.lean").write_text(text)
            report += self.lean(cwd, module)
        return report

    def observe(self, cwd, crate, guards):
        text = (SRC / f"{crate['cases']}.lean").read_text()
        (cwd / "Observe.lean").write_text(f"{text}\nopen {crate['cases']}\n{guards}")
        self.lean(cwd, "Observe", output=False)

    def baseline(self, name, crate, rows):
        cwd = self.out / name / "clean"
        self.translate(name, crate, cwd)
        self.observe(cwd, crate, "".join(f"#guard {row['case']} == {row['clean']}\n" for row in rows))
        report = self.prove(cwd, crate["modules"])
        for module, theorems in crate["modules"].items():
            for theorem in theorems:
                # Reports carry the namespace. Names are unique in a crate.
                lines = re.findall(rf"^'(?:[\w.]+\.)?{re.escape(theorem)}' (.*)$", report, re.M)
                if len(lines) != 1 or not AXIOMS.fullmatch(lines[0]):
                    raise ValueError(f"missing or unexpected axiom report for {module}.{theorem}: {lines}")
        print(f"Proved {name} (overflow checks {self.checks})", flush=True)

    def mutate(self, name, crate, row):
        cwd = self.out / name / row["case"]
        copy = self.tree / "crates" / f"bald-{name}"
        if copy.is_symlink():
            copy.unlink()
            shutil.copytree(ROOT / "crates" / copy.name, copy)
        path = copy / row["file"]
        original = path.read_text()
        path.write_text(original.replace(row["before"], row["after"]))
        try:
            self.translate(name, crate, cwd)
        finally:
            # A new timestamp makes Cargo rebuild this crate for its next user.
            path.write_text(original)
        case, module, theorem = row["case"], row["module"], row["theorem"]
        self.observe(cwd, crate, f"#guard {case} == {row['mutant']} && {case} != {row['clean']}\n")
        self.prove(cwd, dependencies(module, list(crate["modules"])))
        text = (SRC / f"{module}.lean").read_text()
        (cwd / f"{module}.lean").write_text(text)
        done = subprocess.run([self.tools["lean"], f"{module}.lean"], cwd=cwd, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, env={**self.env, "LEAN_PATH": f"{cwd}:{self.tools['libs']}"})
        # Lean fills a failed step with sorryAx and lists a lemma that it
        # gave up on by name, so this also covers a failure in a lemma that
        # the theorem rests on.
        report = re.search(rf"^'(?:[\w.]+\.)?{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", done.stdout, re.M)
        lost = report and set(re.split(r",\s*", report[1])) - {"propext", "Classical.choice", "Quot.sound"}
        if done.returncode <= 0 or not lost:
            raise ValueError(f"expected {case} to invalidate {module}.{theorem}\n{done.stdout}")
        print(f"Rejected {case} in {module}.{theorem} (overflow checks {self.checks})", flush=True)


def tools(fork):
    fork = fork.resolve()
    lean_dir = fork / "backends/lean"

    def read(*cmd, cwd=ROOT):
        env = {key: value for key, value in os.environ.items() if key != "LEAN_PATH"}
        return subprocess.run(cmd, check=True, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE).stdout.strip()

    pin = re.search(r"^pin=(\w+)$", (ROOT / "scripts/check-relr-aeneas.sh").read_text(), re.M)[1]
    charon_pin = (fork / "charon-pin").read_text().split()[-1]
    if (read("git", "rev-parse", "HEAD", cwd=fork) != pin
            or read("git", "rev-parse", "HEAD", cwd=fork / "charon") != charon_pin):
        raise SystemExit(f"Expected kevinheavey/aeneas at {pin} and its pinned Charon")
    read(str(ROOT / "scripts/check-lean-version.sh"), str(lean_dir / "lean-toolchain"), cwd=lean_dir)
    sysroot = read("rustc", f"+{TOOLCHAIN}", "--print", "sysroot")
    old = os.environ.get("LD_LIBRARY_PATH")
    os.environ["LD_LIBRARY_PATH"] = f"{sysroot}/lib" + (f":{old}" if old else "")
    return {
        "charon": fork / "charon/bin/charon", "aeneas": fork / "bin/aeneas",
        "libs": read("lake", "env", "printenv", "LEAN_PATH", cwd=lean_dir),
        "lean": read("lean", "--print-prefix", cwd=lean_dir) + "/bin/lean",
        "cargo_target": os.environ.get("AENEAS_CARGO_TARGET_DIR"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("fork", type=Path, nargs="?")
    parser.add_argument("crates", nargs="*")
    parser.add_argument("--check", action="store_true", help="validate the catalogs without running the tools")
    parser.add_argument("--clean-only", action="store_true", help="skip the mutations")
    parser.add_argument("--keep", type=Path, help="write translations to this new directory and keep them")
    args = parser.parse_args()
    crates, rows = catalog()
    if args.check:
        return
    if not args.fork:
        parser.error("the path to a built Aeneas fork is required")
    if unknown := set(args.crates) - set(crates):
        parser.error(f"unknown crates {sorted(unknown)}")
    selected = {name: crate for name, crate in crates.items() if not args.crates or name in args.crates}
    found = tools(args.fork)

    def run(out):
        def check(checks):
            mode = Mode(checks, found, out)
            for name, crate in selected.items():
                cases = [row for row in rows if row["crate"] == name]
                mode.baseline(name, crate, cases)
                if not args.clean_only:
                    for row in cases:
                        mode.mutate(name, crate, row)
        with ThreadPoolExecutor(max_workers=2) as pool:
            jobs = [pool.submit(check, checks) for checks in (True, False)]
        for error in filter(None, (job.exception() for job in jobs)):
            if not isinstance(error, ValueError):
                raise error
            print(error, file=sys.stderr)
        return any(job.exception() for job in jobs)

    if args.keep:
        args.keep.mkdir(parents=True)
        sys.exit(run(args.keep.resolve()))
    with tempfile.TemporaryDirectory() as temp:
        sys.exit(run(Path(temp)))


if __name__ == "__main__":
    main()
