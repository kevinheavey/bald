"""Check that some name of the program explains each GOT word and PLT entry in Bald's files, for `Stages.ContentsClaim`.

The commands are those of slot_stage.py. Then one word of the GOT, or one relocation that fills such a word, changes in a copy
of each file, which must be noticed.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile

from link_reference_tools import require
import slot_stage


def damaged(data, rng):
    """A copy with another value in a word of the GOT, or none if there is no word that matters."""
    at, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, at+64*i) for i in range(count)]
    text = lambda n: data[rows[names][4]+n:data.index(b"\0", rows[names][4]+n)]
    words = {r[3]+8*i: r[4]+8*i for r in rows if text(r[0]) in (b".got", b".igot") for i in range(r[5]//8)}
    fills = {}
    for r in rows:
        for i in range(r[5]//24 if r[1] == 4 else 0):
            place, info, addend = struct.unpack_from("<QQq", data, r[4]+24*i)
            fills[place] = (r[4]+24*i, info % 2**32, addend)
    choices = []
    for place, offset in words.items():
        if place in fills:
            row, kind, addend = fills[place]
            # The loader adds the addend of these: a load address, a resolver, thread offsets and descriptors.
            if kind in (8, 18, 36, 37):
                choices.append((row+16, addend+1))
        elif struct.unpack_from("<Q", data, offset)[0] > 4096:
            choices.append((offset, struct.unpack_from("<q", data, offset)[0]+1))
    if not choices:
        return None
    out = bytearray(data)
    struct.pack_into("<q", out, *rng.choice(choices))
    return bytes(out)


def judge(job):
    bald, checker, seed, (name, folder, args) = job
    if subprocess.run([bald, "--flavor", "ld.bfd", *args, "-o", "bald"], cwd=folder, capture_output=True).returncode:
        return name, args, []
    files = ["bald"]
    if bad := damaged((folder/"bald").read_bytes(), random.Random(seed)):
        (folder/"damaged").write_bytes(bad)
        files.append("damaged")
    p = subprocess.run([checker, *files, "--", *args], cwd=folder, text=True, capture_output=True)
    return name, args, p.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled ContentsStageMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    parser.add_argument("--random", type=int, default=300)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    totals, bad = Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        commands = slot_stage.commands(Path(root), args.only, args.random, args.seed)
        jobs = [(args.bald.resolve(), args.checker.resolve(), n, c) for n, c in enumerate(commands)]
        for name, command, rows in pool.map(judge, jobs):
            for row in rows:
                word, rest = row.split(" ", 1)
                label = rest.split(":")[0]
                totals[label, word] += 1
                if label == "bald" and word == "unknown":
                    print(name, row, *command)
                if label == "bald" and word == "odd" or label == "damaged" and word == "explains":
                    print(name, row, *command)
                    bad += 1
    print(", ".join(f"{n} {label} {word}" for (label, word), n in sorted(totals.items())))
    require(not bad, f"{bad} files are judged wrongly")


if __name__ == "__main__":
    main()
