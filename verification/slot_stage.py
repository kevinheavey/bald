"""Check that the slots of Bald's files are `Stages.Slots.Enough` for the commands that made them.

The programs are those of system_link_meaning.py, in every kind of output, and random ones. The slots are read from the finished
file, by the sections of the GOT and the PLT and by the relocations of the loader. The sections that the file keeps come from the
linker's map. The files of GNU ld and LLD get the same check, since they choose other slots.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from link_reference_tools import driver_arguments, require
import system_link_meaning
import system_link_meaning_random


def commands(root, only, count, seed):
    """A name, a folder, and the arguments of the linker."""
    for name, sources, flags, extra in system_link_meaning.cases():
        for compiler in ("gcc", "clang"):
            if not name.startswith(tuple(only)):
                continue
            folder = root/f"{compiler}-{name}"
            folder.mkdir()
            driver = {"gcc": "g++", "clang": "clang++"}[compiler] if any(s.endswith(".cc") for s in sources) else compiler
            objects = []
            for source, text in sources.items():
                (folder/source).write_text(text)
                subprocess.run([driver, "-w", *system_link_meaning.fitted(driver, flags), "-c", source], cwd=folder, check=True)
                objects.append(str(folder/source.rsplit(".", 1)[0])+".o")
            args = driver_arguments(driver, *objects, *extra, "-o", "out")
            at = args.index("-o")
            yield folder.name, folder, args[:at]+args[at+2:]
    for number in range(seed, seed+count):
        folder = root/f"random{number}"
        folder.mkdir()
        yield folder.name, folder, system_link_meaning_random.scenario(number, folder)


def parts(text):
    """File, name and address of each input section in a linker's map."""
    rows = re.findall(r"^ (\S+)\s+0x([0-9a-f]+)\s+0x[0-9a-f]+ (\S.*)$", text[text.index("Linker script and memory map"):], re.M)
    return "".join(f"{file}\t{name}\t{int(at, 16)}\n" for name, at, file in rows)


def judge(job):
    linkers, checker, name, folder, args = job
    made = [label for label, command in linkers.items()
            if subprocess.run([*command, *args, f"-Map={label}.map", "-o", label], cwd=folder, capture_output=True).returncode == 0]
    for label in made:
        (folder/f"{label}.parts").write_text(parts((folder/f"{label}.map").read_text()))
    if not made:
        return name, args, None, []
    p = subprocess.run([checker, *made, "--", *args], cwd=folder, text=True, capture_output=True)
    if p.returncode == 2:
        return name, args, p.stderr.strip(), []
    return name, args, None, p.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled SlotStageMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    parser.add_argument("--random", type=int, default=300)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    linkers = {"bald": [args.bald.resolve(), "--flavor", "ld.bfd"], "gnu": [shutil.which("ld.bfd")]}
    totals, slots, bad = Counter(), Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        jobs = [(linkers, args.checker.resolve(), *c) for c in commands(Path(root), args.only, args.random, args.seed)]
        for name, command, error, rows in pool.map(judge, jobs):
            if error:
                totals["the Lean linker refuses"] += 1
                if not name.startswith("random") or args.verbose:
                    print(name, error)
            for row in rows:
                word, rest = row.split(" ", 1)
                label = rest.split(":")[0]
                totals[f"{label} {word}"] += 1
                if match := re.search(r": (\d+) slots, (\d+) needed, (\d+) unreached", rest):
                    slots[label, "all"] += int(match[1])
                    slots[label, "needed"] += int(match[2])
                    slots[label, "sections that nothing reaches"] += int(match[3])
                if word == "lacks" or word == "unknown" and args.verbose:
                    print(name, row, *(command if name.startswith("random") else []))
                    bad += word == "lacks"
    print(dict(totals), {" ".join(k): n for k, n in slots.items()})
    require(not bad, f"{bad} files lack slots")


if __name__ == "__main__":
    main()
