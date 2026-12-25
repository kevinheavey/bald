#!/usr/bin/env python3
"""Compare the instructions that two builds of Bald spend in each function.

    scripts/count-by-function.py OLD NEW [--only REGEX] [--top N] -- ARGUMENTS...

ARGUMENTS are those of a link, with the option that chooses the linker first (`--flavor ld.bfd`). Each build runs once
under callgrind, with one thread and its own output. The table shows the functions whose own instructions changed most.
A change elsewhere can hide a loss in the total, so name your crates with --only: that adds up just the functions whose
name matches. Use release builds, and a real C++ link as well as a synthetic one.
"""

import argparse
import collections
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def count(binary, arguments, scratch):
    """Own instructions of each function, and the hash of the output."""
    scratch.mkdir()
    profile, output = scratch/"profile", scratch/"output"
    environment = {**os.environ, "BALD_CACHE": "0", "XDG_CACHE_HOME": str(scratch)}
    subprocess.run([shutil.which("valgrind"), "--tool=callgrind", f"--callgrind-out-file={profile}", binary, *arguments,
                    "--no-fork", "--threads=1", "-o", output], check=True, capture_output=True, env=environment)
    text = subprocess.run(["callgrind_annotate", "--threshold=100", "--tree=none", "--auto=no", "--show=Ir", profile],
                          check=True, capture_output=True, text=True).stdout
    costs = collections.Counter()
    for line in text.splitlines():
        if (row := re.match(r"\s*([\d,]+) \([^)]*\)\s+(.*)", line)) and "PROGRAM TOTALS" not in line:
            # Inlined code appears once for each source file, and closures get other numbers in another build.
            name = re.sub(r"^\S*?\.rs:", "", re.sub(r" \[.*", "", row[2]))
            costs[re.sub(r"\{closure#\d+\}", "{closure}", name)] += int(row[1].replace(",", ""))
    return costs, hashlib.sha256(output.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("old")
    parser.add_argument("new")
    parser.add_argument("--only", default="", help="functions whose name matches this expression")
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("arguments", nargs="+")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        (old, first), (new, second) = [count(Path(binary).resolve(), options.arguments, Path(folder)/name)
                                       for name, binary in [("old", options.old), ("new", options.new)]]
    print("outputs", "are the same" if first == second else "DIFFER")
    print(f"all functions: {old.total():,} -> {new.total():,} ({new.total()-old.total():+,})")
    names = [name for name in old.keys() | new.keys() if re.search(options.only, name)]
    before, after = (sum(costs[name] for name in names) for costs in (old, new))
    if options.only:
        print(f"matching functions: {before:,} -> {after:,} ({after-before:+,})")
    for name in sorted(names, key=lambda name: -abs(new[name]-old[name]))[:options.top]:
        if new[name] != old[name]:
            print(f"{new[name]-old[name]:+13,} {old[name]:14,} {new[name]:14,}  {name}")


if __name__ == "__main__":
    main()
