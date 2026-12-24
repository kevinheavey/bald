"""Check that every function in the files of Bald and GNU ld has its unwind record, for `Stages.UnwindClaim`.

The commands are those of slot_stage.py. The checker then changes single bytes of the records and of the search table, which must be noticed.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import tempfile

from link_reference_tools import require
import slot_stage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled UnwindStageMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    linkers = {"bald": [args.bald.resolve(), "--flavor", "ld.bfd"], "gnu": [shutil.which("ld.bfd")]}
    totals, bad = Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        jobs = [(linkers, args.checker.resolve(), *c) for c in slot_stage.commands(Path(root), args.only, args.random, args.seed)]
        for name, command, error, rows in pool.map(slot_stage.judge, jobs):
            if error:
                totals["the Lean linker refuses"] += 1
            for row in rows:
                word, rest = row.split(" ", 1)
                label = rest.split(":")[0]
                totals[f"{label} {word}"] += 1
                if match := re.search(r": (\d+) records, (\d+) changes", rest):
                    totals.update({f"{label} records": int(match[1]), f"{label} changes": int(match[2])})
                if sizes := re.search(r"; sizes (\w+)", rest):
                    totals[f"{label} sizes {sizes[1]}"] += 1
                    if label == "bald" and sizes[1] != "fit" and "other sections stay" not in rest:
                        print(name, row, *(command if name.startswith("random") else []))
                        bad += 1
                if assumed := re.search(r"; assumed (\w+) (\d+)", rest):
                    totals.update({f"{label} assumed {assumed[1]}": 1, f"{label} places": int(assumed[2])})
                    if label == "bald" and assumed[1] != "holds":
                        print(name, row, *(command if name.startswith("random") else []))
                        bad += 1
                if word != "lists":
                    print(name, row, *(command if name.startswith("random") else []))
                    bad += word == "wrong"
    print(dict(totals))
    require(totals["bald records"] and not bad, f"{bad} files have wrong records")


if __name__ == "__main__":
    main()
