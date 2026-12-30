"""Check what Bald reads from shared libraries against `Stages.Library.Reads`.

The `show_library` example of bald-dynamic prints what Bald's parser returns. The libraries are those of the system
and random ones with versions, visibilities and tentative definitions. The claim has to cover all of these. Then random bits
of their tables change: Bald may refuse such a file, but if both read it, they have to read the same. Last, there are
libraries with one odd field. The claim leaves most of them out, and `ODD` says why. All of this happens in both modes of Bald.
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


class Fields:
    """A library whose fields can be changed."""

    def __init__(self, data):
        self.data = bytearray(data)
        self.at, self.count = self.get("Q", 40), self.get("H", 60)
        self.names = self.get("Q", self.header(self.get("H", 62))+24)

    def get(self, form, at):
        return struct.unpack_from("<"+form, self.data, at)[0]

    def put(self, form, at, value):
        struct.pack_into("<"+form, self.data, at, value)

    def header(self, i):
        return self.at+64*i

    def text(self, at):
        return bytes(self.data[at:self.data.index(0, at)])

    def kind(self, kind):
        """The number, place and size of the section of this kind."""
        i = next(i for i in range(self.count) if self.get("I", self.header(i)+4) == kind)
        return i, self.get("Q", self.header(i)+24), self.get("Q", self.header(i)+32)

    def named(self, name):
        return next(i for i in range(self.count) if self.text(self.names+self.get("I", self.header(i))) == name)

    def tag(self, *kinds):
        """The place of the first dynamic tag of one of these kinds."""
        _, at, size = self.kind(6)
        return next(p for p in range(at, at+size, 16) if self.get("Q", p) in kinds)

    def spare(self, kind, value):
        """Replace a tag that no linker reads."""
        at = self.tag(0x6ffffffd)
        self.put("Q", at, kind)
        self.put("Q", at+8, value)

    def symbol(self, name):
        i, at, size = self.kind(11)
        strings = self.get("Q", self.header(self.get("I", self.header(i)+40))+24)
        return next((k, at+24*k) for k in range(size//24) if self.text(strings+self.get("I", at+24*k)) == name)

    def version(self, name, value):
        self.put("H", self.kind(0x6fffffff)[1]+2*self.symbol(name)[0], value)


def shorter_chain(lib):
    """The header counts two definitions, and the third has the index of the second."""
    i, at, _ = lib.kind(0x6ffffffd)
    for _ in range(2):
        at += lib.get("I", at+16)
    lib.put("H", at+4, 2)
    lib.put("I", lib.header(i)+44, 2)
    lib.version(b"g", 2)
    lib.version(b"V2", 2)


def second_dynamic(lib):
    i, j = lib.kind(6)[0], lib.named(b".symtab")
    lib.data[lib.header(j)+4:lib.header(j)+64] = lib.data[lib.header(i)+4:lib.header(i)+64]


def unaligned_needs(lib):
    i, at, size = lib.kind(0x6ffffffe)
    rows = lib.data[at:at+size]
    lib.data += bytes(1+-len(lib.data) % 8)
    lib.put("Q", lib.header(i)+24, len(lib.data))
    lib.data += rows


def thread_common(lib):
    _, at = lib.symbol(b"d")
    lib.put("B", at+4, 0x16)
    lib.put("H", at+6, 0xfff2)
    lib.put("Q", at+8, 16)


def hidden(lib):
    """GNU ld can list `__start_x` like this. Its version entry can say that it is local."""
    lib.put("B", lib.symbol(b"w")[1]+5, 2)
    lib.version(b"w", 0)


# What the checker says about a library with one change. `broken`: not `intact`, and the two read it differently.
# `untidy`: Bald refuses it. `reads`: the claim covers it.
ODD = {
    "empty own name": ("reads", lambda lib: lib.put("Q", lib.tag(14)+8, 0)),
    "alignment 0": ("reads", lambda lib: lib.put("Q", lib.header(lib.named(b".data"))+48, 0)),
    "hidden definition": ("reads", hidden),
    "two run paths": ("broken", lambda lib: (lib.put("Q", lib.tag(15, 29), 29), lib.spare(29, lib.get("Q", lib.tag(1)+8)))),
    "two dynamic sections": ("broken", second_dynamic),
    "other strings of definitions": ("broken", lambda lib: lib.put("I", lib.header(lib.kind(0x6ffffffd)[0])+40, lib.named(b".strtab"))),
    "other strings of needs": ("broken", lambda lib: lib.put("I", lib.header(lib.kind(0x6ffffffe)[0])+40, lib.named(b".strtab"))),
    "shorter chain": ("broken", shorter_chain),
    "thread-local common": ("broken", thread_common),
    "writable code": ("broken", lambda lib: lib.put("Q", lib.header(lib.named(b".text"))+8, 7)),
    "size of program headers": ("untidy", lambda lib: lib.put("H", 54, 57)),
    "place of program headers": ("untidy", lambda lib: lib.put("Q", 32, len(lib.data)+8)),
    "audit outside": ("untidy", lambda lib: lib.spare(0x6ffffefc, 1 << 30)),
    "path outside": ("untidy", lambda lib: lib.spare(15 if lib.get("Q", lib.tag(15, 29)) == 29 else 29, 1 << 30)),
    "unaligned needs": ("untidy", unaligned_needs),
    "version without a need": ("untidy", lambda lib: lib.version(b"puts", 99)),
    "version past a gap": ("untidy", lambda lib: lib.version(b"puts", 3)),
    "no local symbol": ("reads", lambda lib: lib.put("I", lib.header(lib.kind(11)[0])+44, 0)),
    "local version of a definition": ("broken", lambda lib: lib.version(b"d", 0)),
    "other revision of needs": ("reads", lambda lib: lib.put("H", lib.get("Q", lib.header(lib.kind(0x6ffffffe)[0])+24), 2)),
}


def odd(folder):
    """A library for each entry of `ODD`."""
    (folder/"odd.s").write_text(""".section .note.GNU-stack,"",@progbits
.data
.balign 64
.zero 64
.globl d, w
.type d,@object
.size d,8
d: .quad 7
.type w,@object
.size w,8
w: .quad puts
.text
.globl f_1, g_2
.type f_1,@function
f_1: ret
.symver f_1,f@@V1
.type g_2,@function
g_2: ret
.symver g_2,g@@V2
""")
    (folder/"odd.map").write_text("V1 {};\nV2 {};\n")
    subprocess.run(["as", "-o", "odd.o", "odd.s"], cwd=folder, check=True)
    subprocess.run(["ld.bfd", "-shared", "--version-script=odd.map", "-soname", "own.so", "-rpath", "/a:/b", "odd.o", "-lc",
                    "-L/usr/lib/x86_64-linux-gnu", "-o", "odd.so"], cwd=folder, check=True)
    data = (folder/"odd.so").read_bytes()
    paths = []
    for name, (_, change) in ODD.items():
        lib = Fields(data)
        change(lib)
        paths.append(folder/f"{name}.odd.so")
        paths[-1].write_bytes(lib.data)
    return paths


def tables(data):
    """The parts of the file that describe its symbols: section headers, and sections that have no code."""
    at, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, at+64*i) for i in range(count)]
    dynamic = {5, 6, 11, 0x6ffffff6, 0x6ffffffd, 0x6ffffffe, 0x6fffffff}
    parts = [(r[4], r[5]) for r in rows if r[1] in dynamic or r[1] == 3 and r[2] & 2]
    return parts+[(at+64*i, 64) for i, r in enumerate(rows) if r[1] in dynamic or r[1] == 3 and r[2] & 2]


# What LLD mode says about them, where that differs.
ODD_LLD = {
    "empty own name": "broken", "version past a gap": "broken", "no local symbol": "untidy", "local version of a definition": "untidy",
    "other revision of needs": "untidy",
}

MODES = [[], ["--lld"]]


def judge(job):
    show, checker, folder, number, paths, *mode = job
    dump = folder/f"dump{number}{''.join(mode)}"
    with open(dump, "w") as out:
        subprocess.run([show, *mode, *paths], stdout=out, check=True)
    p = subprocess.run([checker, *mode, dump], text=True, capture_output=True)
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
        jobs = [(k, mode, files[i:i+20]) for mode in MODES for k, files in (("good", good), ("damaged", damaged)) for i in range(0, len(files), 20)]
        rows = pool.map(judge, [(show, checker, root, n, [p for _, p in files], *mode) for n, (_, mode, files) in enumerate(jobs)])
        for (kind, mode, _), lines in zip(jobs, rows):
            for line in lines:
                if line.startswith(" "):
                    if fault:
                        print(line[:600])
                    continue
                word = line.split(" ", 1)[0]
                totals["".join(mode), kind, word] += 1
                fault = word in ("differs", "bald") or kind == "good" and word in ("untidy", "reference", "broken", "loose")
                bad += fault
                if fault or args.verbose and word == "untidy":
                    print(*mode, line)
        paths = odd(root)
        for mode in MODES:
            said = {}
            for line in judge((show, checker, root, "odd", paths, *mode)):
                name = next((name for name in ODD if f"/{name}.odd.so" in line), None)
                if name and not line.startswith(" "):
                    said[name] = line.split(" ", 1)[0]
            for name, (word, _) in ODD.items():
                word = ODD_LLD.get(name, word) if mode else word
                totals["".join(mode), "odd", said.get(name)] += 1
                if said.get(name) != word:
                    print(*mode, f"{name}: {said.get(name)} instead of {word}")
                    bad += 1
    for mode in MODES:
        print(*mode or ["--gnu"], ", ".join(f"{n} {kind} {word}" for (own, kind, word), n in sorted(totals.items()) if own == "".join(mode)))
    require(not bad, f"{bad} libraries differ")


if __name__ == "__main__":
    main()
