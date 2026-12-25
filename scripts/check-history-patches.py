#!/usr/bin/env python3
"""Replay short Git histories of real projects and check that Bald patches as many of their links as it did.

    scripts/check-history-patches.py --bald target/release/bald [--only lua ripgrep] [--mode bfd] [--jobs 2]

A check that makes a patch safe can also turn ordinary edits into full links, which no test of single edits shows. So run
this before a push that changes when a patch is refused. Each history takes about a minute. It is built commit by commit
by scripts/replay-git-history.py, which also compares each output with a clean link.

The expected counts are of the links that were patched. Other compilers can give others: compare with the linker from
before the change (run this with both), and look at the reasons, which are listed.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
GCC = {"bfd": "-B$TOOLS -fuse-ld=bfd", "lld": "-B$TOOLS"}
CARGO = "RUSTFLAGS=\"-Clinker-features=-lld -Clink-arg=-fuse-ld={mode} -Clink-arg=-B$TOOLS\" cargo build -j2"
CMAKE = ("cmake -S . -B ../b -G Ninja -DCMAKE_BUILD_TYPE=Debug -DCMAKE_C_FLAGS=\"{gcc}\" -DCMAKE_CXX_FLAGS=\"{gcc}\" "
         "-DCMAKE_POLICY_VERSION_MINIMUM=3.5 ")
# Project, last commit, number of commits, setup, build, test, and the links patched in each mode.
HISTORIES = {
    "lua": ("lua/lua", "febad3d255", 60, None,
            "make -j2 CC=\"gcc {gcc}\" CWARNS= MYCFLAGS='-std=c99 -DLUA_USE_LINUX -g' MYLIBS=-ldl MYLDFLAGS=-Wl,-E lua "
            "CFLAGS='-O0 -g -std=c99 -DLUA_USE_LINUX -fno-stack-protector -fno-common'",
            "./lua -e 'print(1+1)'", {"bfd": 66, "lld": 62}),
    "leveldb": ("google/leveldb", "29465588d3", 60,
                CMAKE + "-DLEVELDB_BUILD_TESTS=OFF -DLEVELDB_BUILD_BENCHMARKS=OFF", "cmake --build ../b -j2",
                "../b/leveldbutil dump /nonexistent; test $? = 1", {"bfd": 22, "lld": 22}),
    "yaml-cpp": ("jbeder/yaml-cpp", "fce6a3c2ea", 25, CMAKE + "-DYAML_CPP_BUILD_TESTS=OFF -DYAML_CPP_BUILD_TOOLS=ON", "cmake --build ../b -j2",
                 "echo 'a: [1, 2]' | ../b/util/parse", {"bfd": 46, "lld": 46}),
    "hexyl": ("sharkdp/hexyl", "6ecc29b9c8", 60, None, CARGO, "./target/debug/hexyl Cargo.toml > /dev/null", {"bfd": 20, "lld": 20}),
    "ripgrep": ("BurntSushi/ripgrep", "496a9db8af", 30, None, CARGO, "./target/debug/rg -q ripgrep Cargo.toml", {"bfd": 20, "lld": 20}),
}


def replay(name, mode, options, work):
    """The number of links patched, all links, whether an output was wrong, and the reasons of the others."""
    project, tip, count, setup, build, test, _ = HISTORIES[name]
    clone = options.clones / project.lower()
    if not clone.exists():
        subprocess.run(["git", "clone", "-q", f"https://github.com/{project}", clone], check=True)
    fill = lambda command: command.replace("{gcc}", GCC[mode]).replace("{mode}", mode)
    command = [sys.executable, ROOT/"scripts/replay-git-history.py", clone, "--bald", options.bald, "--work", work, "--range", tip,
               "--count", str(count), "--build", fill(build), "--test", test, *(["--setup", fill(setup)] if setup else [])]
    # Settings of the session that calls this would change what Cargo builds, or how Bald links.
    env = {name: value for name, value in os.environ.items() if not re.match("CARGO_(PROFILE|INCREMENTAL|TARGET|BUILD)|RUSTFLAGS|C(XX)?FLAGS|LDFLAGS|BALD_", name)}
    done = subprocess.run(command, capture_output=True, text=True, env=env)
    file = work/"log/links.jsonl"
    if not file.exists():
        sys.exit(f"{name} {mode}: no link\n{done.stdout}{done.stderr}")
    links = [" ".join(json.loads(line)["route"]) for line in file.open()]
    patched = sum(bool(re.search("(patch|replace)-link:", link)) for link in links)
    reasons = Counter()
    for link in links:
        for reason in re.findall(r"re-place (?:declined|not tried): (.*?)(?= bald:|$)", link):
            reasons[re.sub(r"\b_[RZ]\w+|\b\d+\b", "_", reason)] += 1
    return patched, len(links), done.stdout.splitlines()[-1] if done.returncode else "", reasons


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", choices=HISTORIES, default=list(HISTORIES))
    parser.add_argument("--mode", nargs="+", choices=GCC, default=list(GCC))
    parser.add_argument("--clones", type=Path, default=Path.home()/".cache/bald-histories", help="where the projects are, or will be cloned")
    parser.add_argument("--jobs", type=int, default=2)
    options = parser.parse_args()
    options.bald = options.bald.resolve()
    failed = False

    def one(run):
        with tempfile.TemporaryDirectory(prefix="history-") as folder:
            return run, replay(*run, options, Path(folder)/"work")
    with ThreadPoolExecutor(options.jobs) as pool:
        for (name, mode), (patched, links, wrong, reasons) in pool.map(one, [(n, m) for n in options.only for m in options.mode]):
            least = HISTORIES[name][-1][mode]
            failed |= patched < least or bool(wrong)
            print(f"{name} {mode}: {patched} of {links} links patched, expected {least}{': TOO FEW' if patched < least else ''} {wrong}", flush=True)
            for reason, count in reasons.most_common():
                print(f"  {count:4} {reason[:150]}", flush=True)
    sys.exit(failed)


if __name__ == "__main__":
    main()
