#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Replay one production edit at a time in a temporary archive of HEAD.

Use --check to lint the working tree without Kani. Otherwise select roadmap
IDs or individual named cases, e.g. scripts/kani-mutations.py DRV6 PUB4.
With no selectors run the whole catalog. No developer files are edited.
"""
import argparse
import csv
import os
import re
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from kani import KANI_VERSION, ROOT, installed_version, kani_environment


@dataclass(frozen=True)
class Case:
    name: str
    source: Path
    proof: Path
    harness: str
    before: str
    after: str
    assertion: str


def catalog(root):
    claims = {}
    required = set()
    for line in (root / "clanker-docs/kani-roadmap.md").read_text().splitlines():
        if re.match(r"^\| [A-Z]+\d+ \| ", line):
            key, _, status, _, links, _ = (s.strip() for s in line.strip("|").split("|"))
            claims[key] = dict(re.findall(r"\[(\w+)\]\(\.\./(crates/[^#]+)#L\d+\)", links))
            if status == "Sufficient":
                required.add(key)
    if not required:
        raise ValueError("No sufficient properties found in roadmap")
    cases = {}
    with (root / "scripts/kani-mutations.tsv").open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows) != ["case", "source", "harness", "before", "after", "expected assertion"]:
            raise ValueError("Unexpected mutation catalog format")
        for name, location, harness, before, after, assertion in rows:
            key = name.partition(".")[0]
            if harness not in claims.get(key, {}):
                raise ValueError(f"{name} has no roadmap link to {harness}")
            proof = Path(claims[key][harness])
            crate, _, subpath = location.partition("/")
            source = Path("crates") / f"bald-{crate}" / "src" / (subpath or "lib.rs")
            if not re.fullmatch(r"[a-z0-9-]+(?:/[a-z0-9_/]+\.rs)?", location):
                raise ValueError(f"{name} invalid source path")
            if not all((root / path).is_file() and (root / path).resolve().is_relative_to(root.resolve())
                       for path in (proof, source)):
                raise ValueError(f"{name} invalid source or proof")
            if not re.search(rf"\bfn\s+{re.escape(harness)}\b", (root / proof).read_text()):
                raise ValueError(f"{name} missing harness {harness}")
            if name in cases or before == after or not assertion or (root / source).read_text().count(before) != 1:
                raise ValueError(f"{name} duplicate case, stale edit or missing assertion")
            cases[name] = Case(name, source, proof, harness, before, after, assertion)
            required.discard(key)
    if required:
        raise ValueError(f"Missing mutations for {sorted(required)}")
    return cases


def baseline(status, log):
    covers = re.findall(r"(\d+) of (\d+) cover properties satisfied", log)
    return (
        status == 0 and "Complete - 1 successfully verified harnesses, 0 failures, 1 total." in log
        and bool(covers) and all(int(hit) == int(total) > 0 for hit, total in covers)
    )


def caught(case, status, log):
    if status != 1 or "Complete - 0 successfully verified harnesses, 1 failures, 1 total." not in log:
        return False
    if "unwinding assertion" in log or "unwinding failures" in log:
        return False
    for check in log.split("Failed Checks: assertion failed: ")[1:]:
        match = re.match(r'(.*?)\n File: "([^"]+)", line (\d+),', check, re.S)
        if match and Path(os.path.normpath(match[2])) == case.proof and " ".join(match[1].split()) == case.assertion:
            return True
    return False


def replay(root, case, verified):
    crate = case.proof.parts[1]
    # These proofs need integration tests or cfg(test) helpers.
    test_crates = {
        "bald-elf-relr", "bald-input-cache-index", "bald-input-cache-merge-scan",
        "bald-parallel-write", "bald-pool-topology", "bald-response",
    }
    target = "--tests" if crate in test_crates else "--lib"
    cmd = ["cargo", "kani", target, "-Z", "stubbing", "-p", crate, "--output-format", "terse",
           "--harness", case.harness, "--jobs", "1"]
    env = kani_environment()
    env.update(CARGO_INCREMENTAL="0", CARGO_TARGET_DIR=str(root / "target"))
    path = root / case.source
    original = path.read_text()
    print(f"{case.name} checking {case.harness}", flush=True)
    # Within one archive every mutation starts from exactly the same
    # tree. Never reuse a baseline across invocations or harnesses.
    key = case.proof, case.harness
    for changed in (False, True):
        if not changed and key in verified:
            print(f"{case.name} reusing verified baseline", flush=True)
            continue
        try:
            if changed:
                path.write_text(original.replace(case.before, case.after))
            result = subprocess.run(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        finally:
            if changed:
                path.write_text(original)
        log = result.stdout
        if changed and baseline(result.returncode, log):
            raise SystemExit(f"{case.name} survived")
        ok = caught(case, result.returncode, log) if changed else baseline(result.returncode, log)
        if not ok:
            print(log[-4000:])
            raise SystemExit(f"{case.name} inconclusive {'mutation' if changed else 'baseline'}")
    verified.add(key)
    print(f"{case.name} caught at {case.assertion}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="validate working tree only")
    parser.add_argument("selectors", nargs="*")
    args = parser.parse_args()
    if args.check:
        print(f"Validated {len(catalog(ROOT))} mutation cases")
        return
    if installed_version() != KANI_VERSION:
        raise SystemExit(f"Install Kani {KANI_VERSION} first")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(f"Checking {revision} with Kani {KANI_VERSION}", flush=True)
    with tempfile.TemporaryDirectory(prefix="kani-mutations-") as tmp:
        root = Path(tmp)
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "archive", revision], cwd=ROOT, stdout=archive, check=True)
            archive.seek(0)
            subprocess.run(["tar", "-xf", "-"], cwd=root, stdin=archive, check=True)
        cases = catalog(root)
        names = set(cases) | {key.partition(".")[0] for key in cases}
        if unknown := set(args.selectors) - names:
            parser.error(f"Unknown cases {sorted(unknown)}")
        verified = set()
        for name, case in cases.items():
            if not args.selectors or name in args.selectors or name.partition(".")[0] in args.selectors:
                replay(root, case, verified)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
