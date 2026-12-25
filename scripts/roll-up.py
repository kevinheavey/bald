#!/usr/bin/env python3
"""Bring what is new on the branch `proofs` to `main`, and the other way round.

    scripts/roll-up.py              # merge, check and push
    scripts/roll-up.py --no-push    # merge and check
    scripts/roll-up.py --main-only  # leave proofs alone while a stream tests its landing on it
    scripts/roll-up.py --allow TEST # a test that fails on main in the same way; repeatable

Run it in a clean worktree of its own: it leaves a detached HEAD at the merge. It merges `main` into `proofs`, runs
the quick commit checks, compiles the Lean modules of the reference and all test targets, and runs the tests of the
crates that either side changed since the last roll-up. Then it pushes the merge to `main`, and to `proofs` unless
that has moved: what came to it during the tests waits for the next roll-up. If `main` has moved, it takes in the new
commits. It tests the crates that these change first if `proofs` changed one of them too, else after the push. The
proof suites run apart from this (scripts/changed-proofs.py). It never forces a push.
"""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BRANCHES = ("proofs", "main")


def git(*args, check=True):
    run = subprocess.run(["git", *args], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if check and run.returncode:
        sys.exit(f"roll-up: git {' '.join(args)}\n{run.stdout}")
    return run.stdout.strip() if check else run


def test_targets(paths, targets):
    """The end-to-end targets of `bald` that files under crates/bald/tests belong to, and the files without one.

    `targets` has the main file of each target and what it says."""
    found, lost = set(), []
    for path in paths:
        own = []
        for name, (main, source) in targets.items():
            folder = main.rpartition("/")[0] + "/"
            # Another target's main file is in the same folder only if this one does not declare it.
            module = path.startswith(folder) and path.removeprefix(folder).split("/")[0].removesuffix(".rs")
            if path == main or module and re.search(rf"^(pub )?mod {re.escape(module)};", source, re.M):
                own.append(name)
        found.update(own)
        if not own:
            lost.append(path)
    return found, lost


def bald_targets():
    metadata = json.loads(subprocess.run(
        ["cargo", "metadata", "--locked", "--no-deps", "--format-version=1"],
        cwd=ROOT, stdout=subprocess.PIPE, check=True, text=True).stdout)
    [package] = (p for p in metadata["packages"] if p["name"] == "bald")
    files = {t["name"]: Path(t["src_path"]) for t in package["targets"] if t["kind"] == ["test"]}
    return {name: (path.relative_to(ROOT / "crates/bald").as_posix(), path.read_text()) for name, path in files.items()}


def changed(old, new):
    """The crates that differ between two commits, the test targets of `bald`, and files whose tests are unknown."""
    crates, tests = set(), []
    for path in git("diff", "--name-only", "--no-renames", old, new).splitlines():
        if match := re.fullmatch(r"crates/bald/(tests/.+\.rs)", path):
            tests.append(match[1])
        elif match := re.match(r"crates/([^/]+)/.+\.rs$", path):
            crates.add(match[1])
    targets, lost = test_targets(tests, bald_targets())
    # Whether an edit is patched or linked in full shows only in the tests of whole links.
    if any(re.match(r"bald-(elf-replace|elf-relink|fast-relink)", name) for name in crates):
        targets.add("elf_replace")
    # `bald` itself has too many end-to-end tests to run them for each edit.
    crates = {name for name in crates - {"bald"} if (ROOT / "crates" / name / "Cargo.toml").exists()}
    return crates, targets, lost


def cargo(arguments, allowed):
    """Run `cargo test`, and return the tests that failed without leave."""
    # Without debug information and incremental files, a build takes 3 GB instead of 15.
    env = {**os.environ, "CARGO_INCREMENTAL": "0", "CARGO_PROFILE_DEV_DEBUG": "0"}
    print("roll-up: cargo test", " ".join(arguments), flush=True)
    run = subprocess.run(["cargo", "test", "--locked", "--no-fail-fast", *arguments], cwd=ROOT, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not run.returncode:
        return []
    failed = sorted(set(re.findall(r"^test (\S+)(?: - .*)? \.\.\. FAILED$", run.stdout, re.M)))
    bad = [name for name in failed if name.rsplit("::", 1)[-1] not in allowed]
    # Cargo can also fail without a failed test: a compile error, or a crash.
    if bad or not failed or re.search(r"^error(\[|: could not compile)|\(signal: ", run.stdout, re.M):
        # Leave out the tests that passed: a failed target can come first of many.
        print(re.sub(r"^test .* ok\n", "", run.stdout, flags=re.M))
        return bad or ["the build or a test program"]
    return []


def compiles():
    for command in (["scripts/check-before-commit.sh", "--quick"], ["scripts/check-reference-modules.py"]):
        if subprocess.run(command, cwd=ROOT).returncode:
            sys.exit(f"roll-up: {command[0]} failed")
    print("roll-up: compiling all targets", flush=True)
    if subprocess.run(["cargo", "check", "-q", "--locked", "--workspace", "--all-targets"], cwd=ROOT,
                      env={**os.environ, "CARGO_INCREMENTAL": "0", "CARGO_PROFILE_DEV_DEBUG": "0"}).returncode:
        sys.exit("roll-up: the merge does not compile")


def test(crates, targets, allowed, when=""):
    failed = []
    if crates:
        failed += cargo([part for name in sorted(crates) for part in ("-p", name)], allowed)
    # elf_core links and runs programs, which says that Bald as a whole works.
    failed += cargo(["-p", "bald", *(f"--test={name}" for name in sorted(targets | {"elf_core"}))], allowed)
    if failed:
        sys.exit(f"roll-up: failed{when}: " + ", ".join(failed))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--no-push", action="store_true")
    parser.add_argument("--main-only", action="store_true")
    parser.add_argument("--allow", action="append", default=[], metavar="TEST")
    args = parser.parse_args()
    if git("status", "--porcelain", "--untracked-files=no"):
        sys.exit("roll-up: the worktree has changes")
    git("fetch", "-q", "origin", *BRANCHES)
    proofs, main_ = (git("rev-parse", f"origin/{name}") for name in BRANCHES)
    if proofs == main_:
        return print("roll-up: both branches are the same")
    git("checkout", "-q", "--detach", proofs)
    base = git("merge-base", proofs, main_)
    ours, untested = changed(base, proofs), changed(base, main_)
    own, tested = ours[0], False
    crates, targets, lost = (a.union(b) for a, b in zip(map(set, ours), untested))
    for _ in range(6):
        merge = git("merge", "-m", "Merge main into proofs\n\nStream: 107", main_, check=False)
        if merge.returncode:
            sys.exit(f"roll-up: resolve this, commit, push to proofs and run again\n{merge.stdout}")
        head = git("rev-parse", "HEAD")
        if lost:
            print("roll-up: no known test target for", ", ".join(sorted(lost)))
        compiles()
        # Testing each time that main moves would never end. What it brought has passed there, so it can wait until
        # after the push, unless it is in a crate that proofs changed too.
        if not tested or crates & own:
            test(crates, targets, set(args.allow))
            crates, targets, tested = set(), set(), True
        if args.no_push:
            return print(f"roll-up: {head} passes, not pushed")
        push = git("push", "origin", f"{head}:refs/heads/main", check=False)
        if not push.returncode:
            # What came to proofs during the tests waits for the next roll-up.
            both = not args.main_only and not git("push", "origin", f"{head}:refs/heads/proofs", check=False).returncode
            if crates or targets:
                test(crates, targets, set(args.allow), " after the push")
            return print(f"roll-up: pushed {head} to main" + (" and proofs" if both else "" if args.main_only else ", proofs has moved"))
        git("fetch", "-q", "origin", "main")
        old, main_ = main_, git("rev-parse", "origin/main")
        if old == main_:
            sys.exit(f"roll-up: cannot push to main\n{push.stdout}")
        print("roll-up: main has moved", flush=True)
        new_crates, new_targets, lost = changed(old, main_)
        crates, targets = crates | new_crates, targets | new_targets
    sys.exit("roll-up: main moved each time")


if __name__ == "__main__":
    main()
