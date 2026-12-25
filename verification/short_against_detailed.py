"""Compare the two descriptions of a correct file on damaged programs and libraries.

short_against_detailed.py SHORT_MAIN MEANING_MAIN --linker NAME=PATH... [--seed N] [--count N]

It takes the damaged files of short_program_dynamic.py, and copies with one changed bit in a random section or header. A line with GAP is a copy
that the detailed description (SystemLinkMeaning.lean) accepts and the short one refuses, with the clauses that do so. If the detailed one is to
imply the short one, there can be none at the end. Both judge a copy at the places of the undamaged file.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import random
import re
import struct
import tempfile

import short_program
from short_program import headers, run
import short_program_dynamic as dynamic


def places(b):
    """The parts of a file that are in memory, each with its bytes. The size of a segment is left out, since the description leaves it open."""
    start, count = struct.unpack_from("<Q", b, 40)[0], struct.unpack_from("<H", b, 60)[0]
    sections = [struct.unpack_from("<IIQQQQIIQQ", b, start+64*i) for i in range(count)]
    names = b[sections[struct.unpack_from("<H", b, 62)[0]][4]:]
    parts = {names[s[0]:names.index(b"\0", s[0])].decode(): range(s[4], s[4]+s[5]) for s in sections if s[2] & 2 and s[1] != 8 and s[5]}
    huge = {row+i for row, kind, *_ in headers(b) if kind == 1 for i in range(43, 48)}
    return {**parts, "headers": [i for i in range(64+56*struct.unpack_from("<H", b, 56)[0]) if i not in huge]}


def compare(args, directory, job):
    (kind, made, damage), linker = job
    path, words = made[linker]
    b = path.read_bytes()
    copies = list(damage(path))
    rng, parts = random.Random(f"{args.seed}{kind}{linker}"), places(b)
    for _ in range(args.count):
        part = rng.choice(sorted(parts))
        i = rng.choice(parts[part])
        c = bytearray(b)
        c[i] ^= 1 << rng.randrange(8)
        copies.append((f"{part}+{i-parts[part][0]:#x} {b[i]:#x}->{c[i]:#x}", bytes(c)))
    files = []
    for n, (_, c) in enumerate(copies):
        files.append(path.with_name(f"{path.name}-copy{n}"))
        files[-1].write_bytes(c)
    # The words start with the name of a linker, which the detailed checker takes as an option.
    flavor = ["--flavor=ld.lld"] if linker == "lld" else []
    short, detailed = [], []
    # Each checker keeps what it knows of the copies in memory, so it gets a few at a time. Both start with the good file.
    for first in range(0, len(files), 30):
        batch = files[first:first+30]
        lines = run(args.short, "--like", ",".join(map(str, [path, *batch])), *words, cwd=directory, ok=False).stdout.splitlines()
        short += lines if first == 0 else lines[1:]
        p = run(args.meaning, "--copies", path, path, *batch, "--", *flavor, *words[1:], cwd=directory, ok=False)
        lines = (p.stdout or p.stderr).splitlines()
        detailed += lines if first == 0 else lines[1:]
        assert len(short) == first+len(batch)+1, f"the short checker stopped early at {path.name}, after {len(short)-1} copies"
    for f in files:
        f.unlink()
    if len(detailed) != len(files)+1 or not detailed[0].startswith("means"):
        return [f"{path.name}: the detailed description says about the good file: {detailed[0].split(': ', 1)[-1]}"]
    counts, gaps = dict.fromkeys(["both refuse", "only the short one refuses", "only the detailed one refuses", "both accept"], 0), []
    for (name, _), x, y in zip(copies, short[1:], detailed[1:], strict=True):
        accepts = x.startswith("correct "), y.startswith("means")
        counts[list(counts)[2*accepts[0]+accepts[1]]] += 1
        if accepts == (False, True):
            gaps.append(f"  GAP {path.name} {name}: {', '.join(re.findall(r'\[(\w+(?:\.\w+)?)\]', x))}")
    return [f"{path.name}: {', '.join(f'{what} {n}' for what, n in counts.items())}", *gaps]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("short", type=Path)
    parser.add_argument("meaning", type=Path)
    parser.add_argument("--linker", action="append", required=True, metavar="NAME=PATH")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--count", type=int, default=150)
    args = parser.parse_args()
    args.short, args.meaning = args.short.resolve(), args.meaning.resolve()
    linkers = dict(x.split("=", 1) for x in args.linker)
    ways = dynamic.WAYS
    with tempfile.TemporaryDirectory() as directory:
        d = Path(directory)
        links = dynamic.Links(short_program.Test(args.short, linkers, d), d)
        jobs = [("lib", links.provider("-Wl,-z,lazy"), dynamic.library_damage)]
        jobs += [(name, links.program(name, *ways[name][1], flags=ways[name][0]), damage)
                 for name, damage in (("fixed", dynamic.program_damage), ("packed", dynamic.packed_damage), ("pie", lambda path: []))]
        jobs += [("more", links.provider("-Wl,--hash-style=both", directory="more", flags=["-ftls-model=initial-exec"]), dynamic.other_damage)]
        with ThreadPoolExecutor(2) as pool:
            for lines in pool.map(lambda job: compare(args, d, job), [(job, linker) for job in jobs for linker in linkers]):
                print("\n".join(lines), flush=True)


if __name__ == "__main__":
    main()
