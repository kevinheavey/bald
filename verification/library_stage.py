"""Check what Bald reads from shared libraries against `Stages.Library.Reads`.

The `show_library` example of bald-dynamic prints what Bald's parser returns. The libraries are those of the system
and random ones with versions, visibilities and tentative definitions. Then random bits of their tables change: Bald
may refuse such a file, but if both read it, they have to read the same.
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

FOLDERS = ["/usr/lib/x86_64-linux-gnu", "/usr/lib64"]


def system(count):
    """The libraries of the system, without links and linker scripts."""
    found = sorted({p.resolve() for f in FOLDERS for p in Path(f).glob("*.so*") if p.is_file()})
    found = [p for p in found if p.read_bytes()[:5] == b"\x7fELF\x02"]
    return found if count == 0 else random.Random(count).sample(found, min(count, len(found)))


def made(rng, folder, number):
    """A library with random symbols."""
    text, exports = [".section .note.GNU-stack,\"\",@progbits"], []
    versions = rng.choice([[], ["V1"], ["V1", "V2"]])
    for i in range(rng.randint(1, 8)):
        name = f"n{i}"
        look = rng.choice(["", "", f".protected {name}", f".hidden {name}"])
        text += [f"{rng.choice(['.globl', '.globl', '.weak'])} {name}", look]
        kind = rng.choice(["function", "data", "zeros", "thread", "absolute", "ifunc", "constant", "wanted"])
        size = rng.choice([0, 1, 8, 24])
        spot = f".balign {rng.choice([1, 8, 64])}\n.type {name},@object\n.size {name},{size}\n{name}: .zero 32"
        text.append({
            "function": f".text\n.type {name},@function\n{name}: ret\n.size {name},1", "data": f".data\n.byte 1\n{spot}",
            "zeros": f".bss\n{spot}", "thread": f".section .tdata,\"awT\"\n{spot}", "absolute": f"{name} = {rng.randrange(99)}",
            "ifunc": f".text\n.type {name},@gnu_indirect_function\n{name}: ret", "constant": f".section .rodata\n{spot}",
            "wanted": f".data\n.quad {name}"}[kind])
        if versions and kind not in ("wanted", "absolute") and not look and rng.random() < 0.5:
            own = rng.sample(versions, rng.randint(1, len(versions)))
            for at, version in enumerate(own):
                text += [f".globl {name}_{version}", f".set {name}_{version},{name}"]
                text.append(f".symver {name}_{version},{name}x@{'@' if at == 0 else ''}{version}")
        exports.append(name)
    (folder/f"{number}.s").write_text("\n".join(text)+"\n")
    subprocess.run(["as", "-o", f"{number}.o", f"{number}.s"], cwd=folder, check=True)
    (folder/f"{number}.map").write_text("".join(f"{v} {{}};\n" for v in versions) or "{ global: *; };\n")
    more = [] if rng.random() < 0.3 else ["-soname", f"own{number}.so"]
    more += rng.choice([[], ["-rpath", "/a:$ORIGIN/b"], ["-rpath", "/c", "--disable-new-dtags"]])
    more += rng.choice([[], ["-z", "norelro"], ["--hash-style=sysv"], ["--hash-style=both"]])
    p = subprocess.run([rng.choice(["ld.bfd", "ld.lld"]), "-shared", f"--version-script={number}.map", *more, f"{number}.o", "-lc", "-L/usr/lib/x86_64-linux-gnu",
                        "-o", f"lib{number}.so"], cwd=folder, capture_output=True)
    return folder/f"lib{number}.so" if p.returncode == 0 else None


def tables(data):
    """The parts of the file that describe its symbols: section headers, and sections that have no code."""
    at, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, at+64*i) for i in range(count)]
    dynamic = {5, 6, 11, 0x6ffffff6, 0x6ffffffd, 0x6ffffffe, 0x6fffffff}
    parts = [(r[4], r[5]) for r in rows if r[1] in dynamic or r[1] == 3 and r[2] & 2]
    return parts+[(at+64*i, 64) for i, r in enumerate(rows) if r[1] in dynamic or r[1] == 3 and r[2] & 2]


def judge(job):
    show, checker, folder, number, paths = job
    dump = folder/f"dump{number}"
    with open(dump, "w") as out:
        subprocess.run([show, *paths], stdout=out, check=True)
    p = subprocess.run([checker, dump], text=True, capture_output=True)
    require(p.returncode in (0, 1), (p.returncode, p.stderr))
    dump.unlink()
    return p.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("show", type=Path, help="the compiled show_library")
    parser.add_argument("checker", type=Path, help="the compiled LibraryStageMain")
    parser.add_argument("--system", type=int, default=60, help="how many libraries of the system, 0 for all")
    parser.add_argument("--random", type=int, default=200)
    parser.add_argument("--damaged", type=int, default=1000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--verbose", action="store_true", help="also print why Bald refuses a damaged file")
    args = parser.parse_args()
    show, checker, rng = args.show.resolve(), args.checker.resolve(), random.Random(args.seed)
    totals, bad = Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        root = Path(root)
        own = [p for p in (made(rng, root, i) for i in range(args.random)) if p]
        good = [("system", p) for p in system(args.system)]+[("random", p) for p in own]
        damaged = []
        for i in range(args.damaged if own else 0):
            data = bytearray(rng.choice(own).read_bytes())
            start, size = rng.choice([t for t in tables(data) if t[1]])
            data[start+rng.randrange(size)] ^= 1 << rng.randrange(8)
            damaged.append(("damaged", root/f"damaged{i}.so"))
            damaged[-1][1].write_bytes(data)
        jobs = [(k, files[i:i+20]) for k, files in (("good", good), ("damaged", damaged)) for i in range(0, len(files), 20)]
        kinds = [k for k, _ in jobs]
        rows = pool.map(judge, [(show, checker, root, n, [p for _, p in files]) for n, (_, files) in enumerate(jobs)])
        for kind, lines in zip(kinds, rows):
            for line in lines:
                if line.startswith(" "):
                    if fault:
                        print(line[:600])
                    continue
                word = line.split(" ", 1)[0]
                totals[kind, word] += 1
                fault = word in ("differs", "bald") or kind == "good" and word in ("untidy", "reference", "broken")
                bad += fault
                if fault or args.verbose and word == "untidy":
                    print(line)
    print(", ".join(f"{n} {kind} {word}" for (kind, word), n in sorted(totals.items())))
    require(not bad, f"{bad} libraries differ")


if __name__ == "__main__":
    main()
