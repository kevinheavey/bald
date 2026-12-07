#!/usr/bin/env python3
"""Replay the links of a real `cargo test --no-run` edit loop, linkers only.

capture: build a workspace's test binaries from scratch, then after each of
  --edits code edits (a function appended to --edit-file), with this script
  as rustc's linker. Every link is recorded: its arguments, and the objects
  and rustc temporary directory rustc deletes after it. After each build the
  target directory is snapshotted with hard links (rustc writes changed
  rlibs as new files), so inputs keep their identity across states.

  scripts/bench-cargo-test.py capture --workspace ~/src/nushell \\
      --edit-file crates/nu-protocol/src/lib.rs --edits 3 --out /var/tmp/nu-cap \\
      -- --workspace

run: link each state's links (s0 = the clean build, s1.. the edits) in the
  order Cargo ran them, --jobs at a time, once per linker per round, in a
  balanced order. Each round starts from no outputs and an empty
  $XDG_CACHE_HOME, so s0 is a CI build and later states edits. Writes are
  flushed between states, as minutes of compiling would; that is not timed.
  Times are wall seconds from the first link to the last one's return
  (with detached helpers reaped before the next state).

  scripts/bench-cargo-test.py run /var/tmp/nu-cap --jobs 96 --rounds 3 \\
      bald=target/release/bald mold=/usr/bin/mold lld=/usr/bin/ld.lld

Needs clang (the link driver, with --ld-path) and Cargo. Snapshots of a
large workspace take no space beyond its changed files; the captured
objects take a few GB per state.
"""
import argparse
import ctypes
import json
import os
from pathlib import Path
import re
import resource
import shutil
import statistics
import subprocess
import sys
import time
import uuid
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(Path(__file__).resolve().parent))
import bench_stats  # noqa: E402

TEMP_DIR = re.compile(r"/[^=,]*/rustc[A-Za-z0-9]{6}(?=/)")
SHIM = "BENCH_CARGO_TEST_CAPTURE"


def shim(args):
    """As rustc's linker: link with clang, then record the link."""
    status = subprocess.call(["clang", f"--ld-path={os.environ['BENCH_CARGO_TEST_LD']}"] + args)
    if status:
        sys.exit(status)
    expanded = []
    for arg in args:
        if arg.startswith("@") and os.path.isfile(arg[1:]):
            for line in Path(arg[1:]).read_text().split("\n"):
                if line:
                    expanded.append(line.replace("\\\\", "\0").replace("\\", "").replace("\0", "\\"))
        else:
            expanded.append(arg)
    record = Path(os.environ[SHIM]) / uuid.uuid4().hex[:12]
    record.mkdir(parents=True)
    argv, objs, prev = [], [], None
    for arg in expanded:
        if prev == "-o":
            argv.append("@OUT@")
        else:
            argv.append(arg)
            if (arg.endswith(".o") and os.path.isfile(arg) and not arg.startswith(("/usr/", "/lib"))
                    and not TEMP_DIR.search(arg)):
                saved = record / f"{len(objs)}.o"
                shutil.copy(arg, saved)
                objs.append([os.path.abspath(arg), str(saved)])
        prev = arg
    dirs = []
    for temp in sorted({m.group(0) for a in expanded for m in [TEMP_DIR.search(a)] if m}):
        if os.path.isdir(temp):
            saved = record / f"dir{len(dirs)}"
            shutil.copytree(temp, saved)
            dirs.append([temp, str(saved)])
    output = next((expanded[i + 1] for i, a in enumerate(expanded[:-1]) if a == "-o"), "")
    (record / "link.json").write_text(json.dumps(
        {"cwd": os.getcwd(), "argv": argv, "output": output, "objs": objs, "dirs": dirs}))


def capture(args):
    out = Path(args.out).resolve()
    target = out / "target"
    if out.exists():
        raise SystemExit(f"{out} exists")
    out.mkdir(parents=True)
    edit = Path(args.workspace) / args.edit_file
    original = edit.read_text()
    env = dict(os.environ, CARGO_TARGET_DIR=str(target), BENCH_CARGO_TEST_LD=args.ld,
               RUSTFLAGS=f"-C linker={Path(__file__).resolve()} -C linker-features=-lld")
    cargo = ["cargo", "test", "--no-run", "-q"] + args.cargo
    try:
        for state in range(args.edits + 1):
            if state:
                edit.write_text(original + "\n#[doc(hidden)]\n#[inline(never)]\n"
                                f"pub fn bench_cargo_test_edit() -> u64 {{ std::hint::black_box({state}) }}\n")
            subprocess.run(cargo, cwd=args.workspace, env=dict(env, **{SHIM: str(out / f"s{state}")}),
                           check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["cp", "-al", str(target), str(out / f"t{state}")], check=True)
            print(f"s{state}: {len(list((out / f's{state}').iterdir()))} links", flush=True)
    finally:
        edit.write_text(original)
    shutil.rmtree(target)
    (out / "capture.json").write_text(json.dumps({"states": args.edits + 1, "target": str(target)}))


def load(root, state):
    links = []
    for record in sorted((root / f"s{state}").iterdir(), key=lambda p: p.stat().st_mtime):
        link = json.loads((record / "link.json").read_text())
        link["name"] = Path(link["output"]).name
        links.append(link)
    return links


def settle():
    os.sync()
    while True:
        info = dict(line.split(":", 1) for line in open("/proc/meminfo"))
        if int(info["Dirty"].split()[0]) + int(info["Writeback"].split()[0]) < 256 * 1024:
            return
        time.sleep(0.2)


def reap():
    while True:
        try:
            os.wait()
        except ChildProcessError:
            return


def link_state(root, target, state, links, linker, jobs, out, env):
    """Put the state's snapshot at the captured target path, so command
    lines match and unchanged inputs keep their identity, and link."""
    snapshot = root / f"t{state}"
    settle()
    snapshot.rename(target)

    def one(link):
        for orig, saved in link["dirs"]:
            shutil.rmtree(orig, ignore_errors=True)
            shutil.copytree(saved, orig, copy_function=os.link)
        for orig, saved in link["objs"]:
            Path(orig).unlink(missing_ok=True)
            os.link(saved, orig)
        argv = [str(out / link["name"]) if a == "@OUT@" else a for a in link["argv"]]
        try:
            subprocess.run(["clang", f"--ld-path={linker}"] + argv, cwd=link["cwd"], env=env, check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        finally:
            for orig, _ in link["dirs"]:
                shutil.rmtree(orig, ignore_errors=True)
            for orig, _ in link["objs"]:
                Path(orig).unlink(missing_ok=True)

    try:
        start = time.perf_counter()
        with ThreadPoolExecutor(jobs) as pool:
            list(pool.map(one, links))
        wall = time.perf_counter() - start
        reap()
        return wall
    finally:
        target.rename(snapshot)


def run(args):
    root = Path(args.capture).resolve()
    meta = json.loads((root / "capture.json").read_text())
    target = Path(meta["target"])
    states = range(min(meta["states"], args.steps + 1) if args.steps is not None else meta["states"])
    links = {state: load(root, state) for state in states}
    arms = dict(arm.split("=", 1) for arm in args.linkers)
    ctypes.CDLL(None).prctl(36, 1, 0, 0, 0)  # PR_SET_CHILD_SUBREAPER: reap detached helpers.
    if args.cpus:
        low, _, high = args.cpus.partition("-")
        os.sched_setaffinity(0, range(int(low), int(high or low) + 1))
    base_env = {k: v for k, v in os.environ.items()
                if not k.startswith(("BALD_", "MOLD_", "MAKEFLAGS", "CARGO_MAKEFLAGS"))}
    work = Path(args.work)
    times = {arm: {state: [] for state in states} for arm in arms}
    for r, order in enumerate(bench_stats.balanced_arm_orders(list(arms), args.rounds, "bench-cargo-test")):
        for arm in order:
            shutil.rmtree(work, ignore_errors=True)
            (work / "out").mkdir(parents=True)
            env = dict(base_env, XDG_CACHE_HOME=str(work / "xdg"))
            walls = [link_state(root, target, s, links[s], arms[arm], args.jobs, work / "out", env) for s in states]
            for state, wall in zip(states, walls):
                times[arm][state].append(wall)
            print(f"round {r} {arm:10} " + " ".join(f"{w:7.2f}" for w in walls), flush=True)
    shutil.rmtree(work, ignore_errors=True)
    base = next(iter(arms))
    print("median wall seconds per state (s0 = clean build)")
    for arm in arms:
        print(f"{arm:10} " + " ".join(f"{statistics.median(times[arm][s]):7.2f}" for s in states))
    print(f"speedup over {base} (its time / the linker's; win: the linker is faster)")
    for arm in list(arms)[1:]:
        for state in states:
            # paired_ratio(a, b) is b/a.
            ratio = bench_stats.paired_ratio(times[arm][state], times[base][state], f"bench-cargo-test:{arm}:{state}")
            print(f"{arm:10} s{state}: {ratio[0]:.3f} [{ratio[1]:.3f}, {ratio[2]:.3f}] {bench_stats.verdict(ratio)}")


def main():
    if os.environ.get(SHIM):
        return shim(sys.argv[1:])
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    cap = sub.add_parser("capture")
    cap.add_argument("--workspace", required=True)
    cap.add_argument("--edit-file", required=True, help="a Rust source file, relative to --workspace")
    cap.add_argument("--edits", type=int, default=3)
    cap.add_argument("--out", required=True)
    cap.add_argument("--ld", default=shutil.which("ld.lld") or "ld.lld", help="linker for the captured builds")
    cap.add_argument("cargo", nargs="*", help="arguments after `cargo test --no-run`")
    rep = sub.add_parser("run")
    rep.add_argument("capture")
    rep.add_argument("linkers", nargs="+", help="name=path; the first is the baseline")
    rep.add_argument("--jobs", type=int, default=os.cpu_count())
    rep.add_argument("--cpus", help="pin to a CPU range, e.g. 0-7")
    rep.add_argument("--rounds", type=int, default=3)
    rep.add_argument("--steps", type=int, help="replay s0..sSTEPS only")
    rep.add_argument("--work", default="/var/tmp/bench-cargo-test")
    args = parser.parse_args()
    (capture if args.command == "capture" else run)(args)


main()
