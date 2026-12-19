#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Time clean and incremental builds of merged trees against a baseline tree.

    time_builds.py clean --root DIR --trees base,absorb-2000 --rounds 3 --out results.tsv
    time_builds.py incr  --root DIR --trees base,absorb-2000 --reps 3 --out results.tsv

Trees are directories under --root (the baseline is a plain worktree).
Each build gets a fresh target directory, deleted afterwards, so only one
exists at a time. A build is stopped if free disk falls under --min-free GB.

clean: per round and tree (tree order rotates each round), a clean
`cargo build --workspace` (dev), then `cargo build --release -p bald` in
the same target directory.

incr: per tree, warm `cargo build -p bald` and each site owner's
`cargo test --no-run`, then for each rep and site append a probe function
to the site crate's root file and time `cargo build -p bald` and
`cargo test -p <owner> --no-run`. Site files are restored afterwards.
"""

import argparse
import json
import os
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

SITES = ["bald-input-name", "bald-elf-x86-64", "bald-elf-replace-spaced", "bald-lto-common-order"]


def free_gb():
    st = os.statvfs("/")
    return st.f_bavail * st.f_frsize / 2**30


def run(cmd, cwd, target, log, min_free):
    """Run a cargo command; return (seconds, status). Stops it when disk runs low."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(target))
    with open(log, "a") as f:
        f.write(f"$ {' '.join(cmd)}\n")
        f.flush()
        start = time.monotonic()
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        status = None
        while status is None:
            try:
                status = proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                if free_gb() < min_free:
                    pgid = os.getpgid(proc.pid)
                    assert pgid == proc.pid and pgid > 1 and pgid != os.getpgrp()
                    os.killpg(pgid, signal.SIGTERM)
                    proc.wait()
                    f.write(f"stopped: free disk under {min_free} GB\n")
                    return time.monotonic() - start, "disk"
        return time.monotonic() - start, status


def du_gb(path):
    out = subprocess.run(["du", "-sb", str(path)], capture_output=True, text=True).stdout.split()
    return int(out[0]) / 2**30 if out else 0.0


def record(out, *fields):
    line = "\t".join(str(x) for x in fields)
    print(line, flush=True)
    with open(out, "a") as f:
        f.write(line + "\n")


def site_file(tree, crate):
    mapping = tree / ".crate-merge-map.json"
    moved = json.loads(mapping.read_text()) if mapping.exists() else {}
    if crate in moved:
        root = moved[crate]["root"]
        parts = moved[crate]["module"].split("::")[1:]
        return root, tree / "crates" / root / "src" / Path(*parts) / "mod.rs"
    return crate, tree / "crates" / crate / "src" / "lib.rs"


def clean(args):
    trees = args.trees.split(",")
    for r in range(args.rounds):
        order = trees[r % len(trees):] + trees[:r % len(trees)]
        for t in order:
            tree = args.root / t
            target = args.root / f"target-{t}"
            shutil.rmtree(target, ignore_errors=True)
            log = args.root / "logs" / f"{args.tag}clean-{t}-r{r}.log"
            secs, st = run(["cargo", "build", "--workspace", "--offline"], tree, target, log, args.min_free)
            size = du_gb(target)
            record(args.out, args.tag + "clean-dev", t, r, f"{secs:.2f}", st, f"{size:.1f}GB")
            if st == 0:
                secs, st = run(["cargo", "build", "--release", "-p", "bald", "--offline"], tree, target, log, args.min_free)
                record(args.out, args.tag + "clean-release", t, r, f"{secs:.2f}", st, f"{du_gb(target):.1f}GB")
            shutil.rmtree(target, ignore_errors=True)


def incr(args):
    notest = set(filter(None, os.environ.get("NOTEST", "").split(",")))
    for t in args.trees.split(","):
        tree = args.root / t
        target = args.root / f"target-{t}"
        shutil.rmtree(target, ignore_errors=True)
        log = args.root / "logs" / f"{args.tag}incr-{t}.log"
        sites = [(s, *site_file(tree, s)) for s in SITES]
        originals = {path: path.read_text() for _, _, path in sites}
        try:
            secs, st = run(["cargo", "build", "-p", "bald", "--offline"], tree, target, log, args.min_free)
            record(args.out, args.tag + "warm-build", t, "-", f"{secs:.2f}", st)
            owners = sorted({owner for _, owner, _ in sites})
            for owner in owners:
                if t in notest:
                    continue
                secs, st = run(["cargo", "test", "-p", owner, "--no-run", "--offline"], tree, target, log, args.min_free)
                record(args.out, args.tag + "warm-test", t, owner, f"{secs:.2f}", st)
            for rep in range(args.reps):
                for site, owner, path in sites:
                    with path.open("a") as f:
                        f.write(f"\n#[allow(dead_code)]\nfn __{args.tag.strip('-') or 'x'}_probe_{rep}() -> u32 {{ {rep} }}\n")
                    secs, st = run(["cargo", "build", "-p", "bald", "--offline"], tree, target, log, args.min_free)
                    record(args.out, args.tag + "incr-build", t, f"{site}@{owner}", rep, f"{secs:.2f}", st)
                    if t not in notest:
                        secs, st = run(["cargo", "test", "-p", owner, "--no-run", "--offline"], tree, target, log, args.min_free)
                        record(args.out, args.tag + "incr-test", t, f"{site}@{owner}", rep, f"{secs:.2f}", st)
                    if free_gb() < args.min_free:
                        record(args.out, args.tag + "abort", t, "disk", f"{free_gb():.1f}GB")
                        return
            record(args.out, args.tag + "target-size", t, f"{du_gb(target):.1f}GB")
        finally:
            for path, text in originals.items():
                path.write_text(text)
            shutil.rmtree(target, ignore_errors=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["clean", "incr"])
    ap.add_argument("--trees", required=True)
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--root", type=Path, required=True, help="directory holding the trees")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--tag", default="")
    ap.add_argument("--min-free", type=float, default=6.0)
    args = ap.parse_args()
    (args.root / "logs").mkdir(parents=True, exist_ok=True)
    {"clean": clean, "incr": incr}[args.cmd](args)


if __name__ == "__main__":
    sys.exit(main())
