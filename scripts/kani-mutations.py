#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Replay one production edit at a time in a temporary archive of HEAD.

Use --check to lint the working tree without Kani. Otherwise select roadmap
IDs or individual named cases, e.g. scripts/kani-mutations.py DRV6 PUB4 X03.
Without selectors the whole catalog runs. Use --exact for a nonempty list
of individual cases, or --list to inspect a selection. Shards keep edits
with the same baseline together. With --parallel, up to three workers use separate
copies of the archive and independent Cargo targets. No developer files are edited.
"""
import argparse
import csv
import os
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from queue import SimpleQueue

from kani_coverage import INCOMPLETE
from kani import (ARRAY_CRATES, EXPLICIT_ARRAYS, KANI_VERSION, MINISAT_CRATES, PE_PADDING_BOUNDS, ROOT,
                  balanced_shards, harness_options, installed_version, kani_environment, minisat_options, mutation_groups)

MAX_WORKERS = 3


@dataclass(frozen=True)
class Case:
    name: str
    source: Path
    proof: Path
    harness: str
    before: str
    after: str
    assertion: str
    covers: int = 1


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

    def add(name, location, proof, harness, before, after, assertion, covers=1):
        if not re.fullmatch(r"[A-Za-z0-9_.-]+", name) or not re.fullmatch(r"\w+", harness):
            raise ValueError(f"{name} invalid case or harness name")
        if not re.fullmatch(r"crates/bald-[a-z0-9-]+/(?:src|tests)/[a-zA-Z0-9_/]+\.rs", str(proof)):
            raise ValueError(f"{name} invalid proof path")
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
        cases[name] = Case(name, source, proof, harness, before, after, assertion, covers)

    with (root / "scripts/kani-mutations.tsv").open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows) != ["case", "source", "harness", "before", "after", "expected assertion"]:
            raise ValueError("Unexpected mutation catalog format")
        for name, location, harness, before, after, assertion in rows:
            key = name.partition(".")[0]
            if harness not in claims.get(key, {}):
                raise ValueError(f"{name} has no roadmap link to {harness}")
            add(name, location, Path(claims[key][harness]), harness, before, after, assertion)
            required.discard(key)
    if required:
        raise ValueError(f"Missing mutations for {sorted(required)}")

    # The fixed roadmap excludes these later cross-stage properties.
    # Require one distinct harness for each numbered composition.
    with (root / "scripts/kani-compositions.tsv").open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        if next(rows) != ["case", "source", "proof", "harness", "before", "after", "expected assertion", "covers"]:
            raise ValueError("Unexpected composition catalog format")
        # Numbers are stable IDs: cases removed with their proofs leave gaps.
        targets = set()
        previous = 0
        for name, location, proof, harness, before, after, assertion, covers in rows:
            number = int(name[1:]) if re.fullmatch(r"X\d{2,}", name) else 0
            if number <= previous or (proof, harness) in targets or int(covers) < 1:
                raise ValueError(f"{name} missing or duplicate composition")
            previous = number
            targets.add((proof, harness))
            add(name, location, Path(proof), harness, before, after, assertion, int(covers))
        if len(targets) != 136:
            raise ValueError("Incomplete composition catalog")
    return cases


def select(cases, selectors, exact, index, count):
    if not 1 <= index <= count:
        raise ValueError("--shard requires 1 <= INDEX <= COUNT")
    if exact and not selectors:
        raise ValueError("--exact requires at least one case")
    names = set(cases)
    if not exact:
        names.update(key.partition(".")[0] for key in cases)
    if unknown := set(selectors) - names:
        raise ValueError(f"Unknown cases {sorted(unknown)}")
    selected = [case for name, case in cases.items()
                if not selectors or name in selectors or (not exact and name.partition(".")[0] in selectors)]
    if not selected:
        raise ValueError("Empty mutation selection")
    if count == 1:
        return selected

    _, shards = balanced_shards(mutation_groups(selected), count)
    return [cases[name] for name in shards[index - 1]] if index <= len(shards) else []


def incomplete(log):
    # Kani can print a partial result with a normal summary after CBMC
    # exhausts memory. Never count that result on either side of the edit.
    return INCOMPLETE.search(log)


def baseline_covers(status, log):
    if status or incomplete(log) or "Complete - 1 successfully verified harnesses, 0 failures, 1 total." not in log:
        return 0
    covers = re.findall(r"(\d+) of (\d+) cover properties satisfied", log)
    if len(covers) != 1 or covers[0][0] != covers[0][1]:
        return 0
    return int(covers[0][0])


def baseline(status, log, required=1):
    return baseline_covers(status, log) >= required


def caught(case, status, log):
    if status != 1 or "Complete - 0 successfully verified harnesses, 1 failures, 1 total." not in log:
        return False
    if incomplete(log) or "unwinding assertion" in log or "unwinding failures" in log:
        return False
    for check in log.split("Failed Checks: assertion failed: ")[1:]:
        match = re.match(r'(.*?)\n File: "([^"]+)", line (\d+),', check, re.S)
        if match and Path(os.path.normpath(match[2])) == case.proof and " ".join(match[1].split()) == case.assertion:
            return True
    return False


def verify(root, env, command, case):
    def run(args):
        return subprocess.run(args, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    crate = case.proof.parts[1]
    cmd = [*command, "--output-format", "terse", "--jobs", "1"]
    if crate == "bald-gc-mark":
        # Loop identifiers can change when a mutation is compiled.
        listing = run([*command, "-Z", "unstable-options", "--output-format", "old", "--cbmc-args", "--show-loops"])
        if listing.returncode or incomplete(listing.stdout):
            return subprocess.CompletedProcess(command, 2, listing.stdout)
        options, _ = harness_options("closure::" + case.harness, listing.stdout,
                                     ("--arrays-uf-never", "--no-sat-preprocessor"))
        if "--unwindset" not in options:
            return subprocess.CompletedProcess(command, 2, "Missing GC loop bounds")
        cmd.extend(["--solver", "minisat", *options])
    elif crate == "bald-pe-driver-lld-options":
        cmd.extend(PE_PADDING_BOUNDS)
    elif crate in {"bald-elf-replace-relr", "bald-output-dyn-relocs"}:
        cmd.extend(["-Z", "unstable-options", "--cbmc-args", "--object-bits", "11"])
    elif crate in MINISAT_CRATES:
        cmd.extend(minisat_options(crate))
    elif crate in ARRAY_CRATES:
        cmd.extend(EXPLICIT_ARRAYS)
    elif case.harness == "directory_recovers_each_byte":
        cmd.append("--no-assertion-reach-checks")
    return run(cmd)


def replay(root, case, verified):
    crate = case.proof.parts[1]
    # These proofs need integration tests or cfg(test) helpers.
    test_crates = {
        "bald-elf-relr", "bald-elf-replace-image", "bald-elf-replace-relr",
        "bald-input-cache-index", "bald-input-cache-merge-scan",
        "bald-parallel-write", "bald-response",
        "bald-elf-replace-imports-kept", "bald-gc-mark", "bald-layout-settle",
        "bald-layout-script-segments", "bald-layout-veneer", "bald-output-dyn-relocs", "bald-output-patch", "bald-pauth-relr",
        "bald-pdb-msf", "bald-reloc",
    }
    target = "--tests" if crate in test_crates else "--lib"
    command = ["cargo", "kani", target, "-Z", "stubbing", "-p", crate, "--harness", case.harness]
    if crate in {"bald-elf-relr", "bald-elf-replace-relr", "bald-output-dyn-relocs"}:
        command.extend(["-Z", "loop-contracts"])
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
            if verified[key] < case.covers:
                return "insufficient baseline coverage"
            print(f"{case.name} reusing verified baseline", flush=True)
            continue
        try:
            if changed:
                path.write_text(original.replace(case.before, case.after))
            try:
                result = verify(root, env, command, case)
            except OSError as error:
                return f"could not run verifier: {error}"
        finally:
            if changed:
                path.write_text(original)
        log = result.stdout
        if changed and baseline(result.returncode, log):
            return "survived"
        ok = caught(case, result.returncode, log) if changed else baseline(result.returncode, log, case.covers)
        if not ok:
            print(log[-4000:])
            return "inconclusive mutation" if changed else "inconclusive baseline"
        if not changed:
            verified[key] = baseline_covers(result.returncode, log)
    print(f"{case.name} caught at {case.assertion}", flush=True)


def replay_batch(root, cases):
    verified = {}
    results = {}
    for case in cases:
        reason = replay(root, case, verified)
        results[case.name] = reason
        if reason:
            print(f"{case.name} {reason}", flush=True)
    return results


def parallel_batches(cases):
    # Keep the largest solver jobs isolated.
    exclusive = {
        "bald-response", "bald-pdb-msf", "bald-layout-dyn-gnu-order", "bald-args-parse-b",
    }
    shared = {case.name: case for case in cases if case.proof.parts[1] not in exclusive}
    groups = sorted(mutation_groups(shared.values()), key=lambda group: group[0], reverse=True)
    if len(groups) < 2:
        return cases, []
    serial = [case for case in cases if case.name not in shared]
    return serial, [[shared[name] for name in names] for _, names in groups]


def replay_parallel(root, cases):
    serial, groups = parallel_batches(cases)
    if not groups:
        return replay_batch(root, serial)

    # Start the longest groups first. Whichever worker finishes next takes
    # a whole harness, including every edit that reuses its clean baseline.
    workers = min(MAX_WORKERS, len(groups))
    pending = SimpleQueue()
    for group in groups:
        pending.put(group)
    for _ in range(workers):
        pending.put(None)

    def consume(checkout):
        return replay_batch(checkout, (case for group in iter(pending.get, None) for case in group))

    # Copy the pristine archive before any edits or builds. Each worker owns
    # its source files, target directory and verified baseline counts.
    with tempfile.TemporaryDirectory(prefix="kani-mutations-") as tmp:
        tmp_path = Path(tmp)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            if workers > 1:
                copies = list(pool.map(
                    lambda idx: shutil.copytree(root, tmp_path / str(idx), symlinks=True),
                    range(1, workers),
                ))
            else:
                copies = []
            roots = [root, *copies]
            results = {}
            for batch in pool.map(consume, roots):
                results.update(batch)
    results.update(replay_batch(root, serial))
    return results


def run_cases(root, cases, *, parallel=False):
    results = replay_parallel(root, cases) if parallel else replay_batch(root, cases)
    passed = [case.name for case in cases if results[case.name] is None]
    failures = {case.name: results[case.name] for case in cases if results[case.name] is not None}
    print(f"Caught {len(passed)} of {len(cases)} mutations: {' '.join(passed)}", flush=True)
    if failures:
        for name, reason in failures.items():
            print(f"FAIL {name} {reason}", flush=True)
            if "GITHUB_ACTIONS" in os.environ:
                print(f"::error::Kani mutation {name} did not produce its expected counterexample")
        raise SystemExit(f"{len(failures)} mutation checks failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="print selected working-tree case names without verification")
    mode.add_argument("--check", action="store_true", help="validate working tree only")
    parser.add_argument("--parallel", action="store_true", help="replay independent harness groups in separate checkouts")
    parser.add_argument("--exact", action="store_true", help="select individual cases only, without their families")
    parser.add_argument("--shard", nargs=2, type=int, metavar=("INDEX", "COUNT"), help="select one shard, numbered from 1")
    parser.add_argument("selectors", nargs="*")
    args = parser.parse_args()
    if args.check:
        if args.exact or args.shard or args.selectors:
            parser.error("--check validates the entire catalog and takes no selection")
        print(f"Validated {len(catalog(ROOT))} mutation cases")
        return
    shard = args.shard or (1, 1)
    if args.list:
        for case in select(catalog(ROOT), args.selectors, args.exact, *shard):
            print(case.name)
        return
    if installed_version() != KANI_VERSION:
        raise SystemExit(f"Install Kani {KANI_VERSION} first")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    print(f"Checking {revision} with Kani {KANI_VERSION}", flush=True)
    with tempfile.TemporaryDirectory(prefix="kani-mutations-") as tmp:
        root = Path(tmp)
        with subprocess.Popen(["git", "archive", revision], cwd=ROOT, stdout=subprocess.PIPE) as arch:
            try:
                subprocess.run(["tar", "-xf", "-"], cwd=root, stdin=arch.stdout, check=True)
            finally:
                if arch.stdout:
                    arch.stdout.close()
            if arch.wait():
                raise subprocess.CalledProcessError(arch.returncode, arch.args)
        selected = select(catalog(root), args.selectors, args.exact, *shard)
        if not selected:
            print(f"No mutations assigned to shard {shard[0]} of {shard[1]}")
            return
        run_cases(root, selected, parallel=args.parallel)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
