"""Check the runtime tables of PE files from LLD, Bald and GNU ld.

PeLinkRuntimeReplay must accept every file, agree with llvm-readobj about
what it holds, and reject damaged copies for the right reason. Under Wine,
Windows' own searches must find what the checker says that they find.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess
import tempfile

from pe_link_runtime_inputs import (ARM64, CXX, FLOATS, FUNCTIONS, I386, NESTED, RESOURCES, VERSION_2, X64,
                                    named_resources)

TRIPLES = {"x64": "x86_64", "arm64": "aarch64", "i386": "i686"}
# Offsets of the load configuration fields damaged below.
CONFIG = {"x64": dict(cookie=88, slot=112, functions=128, flags=144),
          "arm64": dict(cookie=88, slot=112, functions=128, flags=144),
          "i386": dict(cookie=60, slot=72, functions=80, flags=88, handlers=64)}


def require(test, message):
    if not test:
        raise SystemExit(message)


def run(argv, **options):
    p = subprocess.run(list(map(str, argv)), text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, **options)
    require(p.returncode == 0, f"{shlex.join(map(str, argv))}\n{p.stdout}{p.stderr}")
    return p


class File:
    """A PE file, to find the position of an address."""

    def __init__(self, path):
        self.data = path.read_bytes()
        pe = self.u32(60)
        count, = struct.unpack_from("<H", self.data, pe + 6)
        optional, = struct.unpack_from("<H", self.data, pe + 20)
        self.small = struct.unpack_from("<H", self.data, pe + 24)[0] == 0x10b
        self.width = 4 if self.small else 8
        self.base = self.u32(pe + 52) if self.small else struct.unpack_from("<Q", self.data, pe + 48)[0]
        self.directories = pe + (120 if self.small else 136)
        table = pe + 24 + optional
        self.sections = {}
        for p in range(table, table + 40 * count, 40):
            name = self.data[p:p + 8].rstrip(b"\0").decode()
            self.sections[name] = struct.unpack_from("<IIII", self.data, p + 8)

    def u32(self, p):
        return struct.unpack_from("<I", self.data, p)[0]

    def directory(self, i):
        return struct.unpack_from("<II", self.data, self.directories + 8 * i)

    def at(self, address):
        for _, start, size, offset in self.sections.values():
            if start <= address < start + size:
                return offset + address - start
        raise SystemExit(f"no section holds {address:#x}")

    def read(self, address, n=4):
        return int.from_bytes(self.data[self.at(address):][:n], "little")

    def pointer(self, address):
        value = self.read(address, self.width)
        return value and value - self.base


def expected(path, readobj, arch):
    """The dump that the checker should print, from llvm-readobj's report."""
    text = run([readobj, "--unwind", "--coff-tls-directory", "--coff-load-config", "--coff-resources", path]).stdout
    f = File(path)
    out = []
    number = lambda s: int(s, 0)
    rva = lambda s: number(s) - f.base
    get = lambda block, name: re.search(rf"^\s*{name}: (?:.*\()?(-|0x[0-9A-F]+|\d+)\)?", block, re.M)[1]
    unwind = text[text.find("UnwindInformation ["):]
    unwind = unwind[:unwind.find("\n]")] if arch != "i386" else ""
    for block in unwind.split("  RuntimeFunction {")[1:]:
        steps = []
        if arch == "x64":
            block, _, chained = block.partition("Chained {")
            out.append(f"function {rva(get(block, 'StartAddress'))} {rva(get(block, 'EndAddress'))}")
            for at, op, detail in re.findall(r"(0x\w\w): (\w+) ?(.*)", block):
                steps.append((number(at), re.sub("_(SMALL|LARGE|FAR)$", "", op), detail))
            register = get(block, "FrameRegister")
            out.append(f"record {get(block, 'Version')} {get(block, 'PrologSize')} "
                       + ("0 0" if register == "-" else f"{number(register)} {number(get(block, 'FrameOffset'))}"))
            out += [f"step {at} {op} {re.sub('reg=RBP, offset=.*', '', detail) if op == 'SET_FPREG' else detail}".strip()
                    for at, op, detail in steps]
            if chained:
                out.append(f"chain {rva(get(chained, 'StartAddress'))}")
            if "  Handler: " in block:
                out.append(f"handler {rva(get(block, 'Handler'))}")
            continue
        start = rva(get(block, "Function"))
        out.append(f"function {start} {start + number(get(block, 'FunctionLength'))}")
        if "Fragment: " in block:
            fields = [number(get(block, name)) for name in ("RegF", "RegI", "CR", "FrameSize")]
            fields[0] += fields[0] != 0
            home = "HomedParameters: Yes" in block
            out.append(f"packed {int('Fragment: Yes' in block)} {fields[0]} {fields[1]} {int(home)} {fields[2]} {fields[3]}")
            continue
        listed = {name: re.findall(r"; (.*)", steps) for name, steps in
                  re.findall(r"^\s*(Prologue|Epilogue) \[\n(.*?)\n\s*\]\n", block, re.M | re.S)}
        out += [f"step {s}" for s in listed["Prologue"][:-1]]
        if "EpiloguePacked: Yes" in block:
            # It ends the function, and its end mark stands for the return.
            out.append(f"epilogue {number(get(block, 'FunctionLength')) - 4 * len(listed.get('Epilogue', listed['Prologue']))}")
        out += [f"epilogue {4 * number(at)}" for at in re.findall(r"StartOffset: (\d+)", block)]
        if "ExceptionHandler [" in block:
            out.append(f"handler {rva(get(block, 'Routine'))}")
    if "TLSDirectory {\n  Start" in text:
        block = text[text.index("TLSDirectory {"):]
        align = re.search(r"ALIGN_(\d+)BYTES", block)
        out.append("tls " + " ".join(str(rva(get(block, name))) for name in
                                     ("StartAddressOfRawData", "EndAddressOfRawData", "AddressOfIndex")) +
                   f" {number(get(block, 'SizeOfZeroFill'))} {align[1] if align else 1}")
    if "LoadConfig [" in text:
        block = text[text.index("LoadConfig ["):]
        out.append(f"config {number(get(block, 'Size'))} {number(get(block, 'DependentLoadFlags'))} "
                   f"{rva(get(block, 'SecurityCookie'))} {number(re.search(r'GuardFlags .*[(](.*)[)]', block)[1])}")
        for ours, theirs in (("handlers", "SEHTable"), ("functions", "GuardFidTable"), ("imports", "GuardIatTable"),
                             ("jumps", "GuardLJmpTable"), ("continuations", "GuardEHContTable")):
            found = re.search(rf"^{theirs} \[\n(.*?)^\]", block, re.M | re.S)
            rows = [rva(s) for s in re.findall(r"0x[0-9A-F]+", found[1])] if found else []
            if rows:
                out.append(f"{ours} {' '.join(map(str, rows))}")
    kind = name = None
    for line in text[text.find("Resources ["):].splitlines():
        if m := re.match(r"\s*(Type|Name|Language): (?:.*\(ID (\d+)\)|(\S+)) \[", line):
            value = m[2] or f'"{m[3]}"'
            if m[1] == "Type":
                kind = value
            elif m[1] == "Name":
                name = value
            else:
                language = value
        elif m := re.match(r"\s*(DataRVA|DataSize|Codepage): (\w+)", line):
            if m[1] == "DataRVA":
                resource = f"resource {kind} {name} {language} {number(m[2])}"
            elif m[1] == "DataSize":
                resource += f" {number(m[2])}"
            else:
                out.append(f"{resource} {number(m[2])}")
    return out


UNWIND = {"function", "record", "step", "chain", "handler", "epilogue", "packed"}
REGISTERS = "RAX RCX RDX RBX RSP RBP RSI RDI R8 R9 R10 R11 R12 R13 R14 R15".split()


def arm_step(name, *args):
    """How llvm-readobj writes an operation of a prologue."""
    n = [int(x) for x in args if x.isdigit()]
    if name == "allocate":
        return f"sub sp, #{n[0]}"
    if name == "frame":
        return f"add fp, sp, #{n[0]}" if n[0] else "mov fp, sp"
    if name == "saveReturn":
        return f"stp x{n[0]}, lr, [sp, #{n[1]}]"
    if name == "save":
        first, count, offset = n
        kind = "d" if args[0] == "true" else "x"
        names = ", ".join(f"{kind}{first + i}" for i in range(count))
        return f"{'stp' if count == 2 else 'str'} {names}, [sp, #{f'-{offset}]!' if args[-1] == 'true' else f'{offset}]'}"
    return {"skip": "nop", "signReturn": "pacibsp", "endChained": "end_c", "saveNext": "save next",
            "system": {"232": "trap frame", "233": "machine frame", "234": "context"}.get(args[0] if args else "")}[name]


def dump(replay, path, arch):
    """The checker's own dump, in the words of `expected`."""
    p = subprocess.run([replay, path], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(p.returncode == 0 and not p.stderr, f"rejected {path}: {p.stderr}")
    out = []
    for line in p.stdout.splitlines():
        kind, *rest = line.replace("PeLink.X64.Step.", "").replace("PeLink.Arm64.Step.", "").split()
        if kind == "function":
            line = f"function {rest[0]} {rest[1]}"
        elif kind == "epilogue":
            line = f"epilogue {rest[0]}"
        elif kind == "callbacks":
            f = File(path)
            width = f.width
            table = f.pointer(f.directory(9)[0] + 3 * width)
            for i, callback in enumerate(map(int, rest + ["0"])):
                require(f.pointer(table + width * i) == callback, f"wrong callbacks in {path}")
            continue
        elif kind == "step" and arch == "arm64":
            line = f"step {arm_step(*rest)}"
        elif kind == "step":
            at, op, *n = rest
            line = f"step {at} " + {
                "push": lambda r: f"PUSH_NONVOL reg={REGISTERS[int(r)]}",
                "allocate": lambda size: f"ALLOC size={size}",
                "frame": lambda: "SET_FPREG",
                "save": lambda r, to: f"SAVE_NONVOL reg={REGISTERS[int(r)]}, offset=0x{int(to):X}",
                "saveVector": lambda r, to: f"SAVE_XMM128 reg=XMM{r}, offset=0x{int(to):X}",
                "machine": lambda error: f"PUSH_MACHFRAME errcode={'yes' if error == 'true' else 'no'}",
            }[op](*n)
        out.append(line)
    return out


def damages(path, arch):
    """Changes to one table at a time, with the error that each must give."""
    f = File(path)
    word = lambda n: struct.pack("<I", n & 0xffffffff)
    pointer = lambda a: (f.base + a).to_bytes(f.width, "little")
    data = f.sections[".rdata"][1]
    out = []

    def add(address, value, error):
        out.append((f.at(address), value, error))

    def entry(i, value, error):
        out.append((f.directories + 8 * i, value, error))

    table, size = f.directory(3)
    if arch == "x64":
        rows = [struct.unpack_from("<III", f.data, f.at(table + p)) for p in range(0, size, 12)]
        entry(3, word(table) + word(size - 1), "invalid extent of the exception directory")
        entry(3, word(table) + word(0x7ffffff8), "a directory is reserved or not in one section")
        for i in {0, len(rows) // 2, len(rows) - 2}:
            p, a, b = table + 12 * i, rows[i], rows[i + 1]
            add(p, struct.pack("<6I", *b, *a), "out of order")
            add(p + 4, word(b[0] + 1), "out of order")
            add(p + 12, struct.pack("<3I", *a), "out of order")
            add(p + 8, word(a[2] + 2), "")
            add(p + 8, word(0x7ffffff0), "unmapped field")
            add(p, word(a[1]), "out of order")
        last, row = table + size - 12, rows[-1]
        add(last, struct.pack("<II", data, data + 4), "" if data < rows[-2][1] else "is not code")
        add(last + 4, word(row[0]), "empty function")
        seen = set()
        for start, stop, info in rows:
            head = f.data[f.at(info):][:4]
            shape = (head[0] >> 3, head[2] != 0)
            if shape in seen:
                continue
            seen.add(shape)
            add(info, bytes([head[0] & 0xf8 | 3]), "unsupported unwind record version 3")
            add(info, bytes([head[0] | 0xf8]), "invalid unwind flags")
            after = info + 4 + (head[2] + 1) // 2 * 4
            if stop - start < 255:
                add(info + 1, b"\xff", "is longer than its function")
            if head[2]:
                add(info + 4, bytes([head[1] + 1]), "unordered unwind operations")
                add(info + 5, b"\x0b", "invalid or truncated unwind operation")
            if head[0] >> 3 in (1, 2, 3):
                add(after, word(data), "is not code")
            if head[0] >> 3 == 4:
                add(after, word(start - 1), "continues no function")
                add(after, struct.pack("<III", start, stop, info), "endless chain")
    elif arch == "arm64":
        rows = [struct.unpack_from("<II", f.data, f.at(table + p)) for p in range(0, size, 8)]
        entry(3, word(table) + word(size - 4), "invalid extent of the exception directory")
        add(table, struct.pack("<4I", *rows[1], *rows[0]), "out of order")
        add(table, word(rows[0][0] + 2), "")
        kinds = set()
        for i, (start, info) in enumerate(rows):
            p = table + 8 * i
            add(p + 4, word(info | 3), "unsupported unwind row")
            if info % 4:
                if 1 not in kinds and info >> 13 & 0x3ff:
                    add(p + 4, word(info & 0x7fffff), "" if info >> 23 == 0 else "frame of a packed")
                    add(p + 4, word(info & ~0xf0000 | 11 << 16 | 511 << 23), "too many registers")
                    add(p + 4, word(info & ~0x1ffc), "")
                    kinds.add(1)
                continue
            head = f.read(info)
            single, handler = head >> 21 & 1, head >> 20 & 1
            count = 0 if single else head >> 22 & 31
            if (single, handler, count) in kinds:
                continue
            kinds.add((single, handler, count))
            add(info, word(head | 1 << 18), "unsupported unwind record version")
            codes = info + 4 + 4 * count
            words = head >> 27
            add(codes, b"\xfa", "unsupported unwind operation 250")
            add(codes, b"\xe3" * 4 * words, "unterminated unwind operations")
            add(info, word(head & ~0x3ffff | 1), "")
            if count:
                add(info + 4, word(f.read(info + 4) & ~0x3ffff | 0x3ffff), "epilogue outside its function")
            if handler:
                add(codes + 4 * words, word(data), "is not code")
    else:
        entry(3, word(data) + word(12), "i386 has no exception directory")

    tls, size = f.directory(9)
    if tls:
        w = f.width
        start, stop, index, calls = (f.pointer(tls + w * i) for i in range(4))
        entry(9, word(tls) + word(size - 4), "invalid size of the TLS directory")
        add(tls, pointer(stop + 1), "invalid TLS template")
        if f.read(tls + 4 * w + 4):
            add(tls, pointer(start + 1), "misaligned TLS template")
        add(tls, bytes(w), "rebased null pointer" if relocated(f) else "only one end")
        add(tls + w, pointer(0x7ffffff0 if f.small else 0x7ffffffff0), "is outside the image")
        add(tls + 2 * w, pointer(data), "invalid address of the TLS index")
        add(tls + 2 * w, pointer(index + 1), "invalid address of the TLS index")
        add(tls + 4 * w + 4, word(1), "invalid TLS characteristics")
        if calls:
            add(calls, pointer(data), "TLS callback is not code")
        drop_relocation(f, out, tls + 2 * w)

    config, size = f.directory(10)
    if config:
        fields, w = CONFIG[arch], f.width
        entry(10, word(config) + word(size - 8), "invalid size of the load configuration")
        add(config, word(0x100000), "unmapped load configuration")
        add(config + fields["cookie"], pointer(data), "invalid address of the stack cookie")
        slot = f.pointer(config + fields["slot"])
        add(slot, pointer(data), "invalid guard function slot")
        drop_relocation(f, out, slot)
        for name in fields.keys() & {"functions", "handlers"}:
            rows, count = f.pointer(config + fields[name]), f.read(config + fields[name] + w, w)
            add(config + fields[name] + w, word(0x7fffffff), "unmapped table")
            add(rows, word(f.read(rows + 4)) + word(f.read(rows)), "unordered table")
            add(rows + 4, word(f.read(rows)), "unordered table")
            add(rows + 4 * (count - 1), word(f.sections[".data"][1]), "is not code")
        add(config + fields["flags"], word(0x100), "guard flags disable a table")
        if arch != "i386":
            add(config + 104, word(1), "in a missing table")
            add(config + 200, pointer(data), "has no base relocation" if relocated(f) else "for two machines")
        add(config + (140 if f.small else 228), b"\1", "dynamic value relocations")

    top, size = f.directory(2)
    if top:
        named, numbered = struct.unpack_from("<HH", f.data, f.at(top + 12))
        rows = top + 16 + 8 * named
        first, second = (f.data[f.at(rows + 8 * i):][:8] for i in range(2))
        add(rows, second + first, "unordered resource directory")
        add(rows, word(0x10000), "invalid resource number")
        add(rows + 4, word(f.read(rows + 4) & 0x7fffffff), "does not have three levels")
        add(rows + 4, word(0x80000000 | size), "outside the directory")
        leaf = top
        for _ in range(3):
            leaf = top + (f.read(leaf + 16 + 8 * struct.unpack_from("<H", f.data, f.at(leaf + 12))[0] + 4) & 0x7fffffff)
        add(leaf, word(0x7ffffff0), "unmapped resource")
        add(leaf + 4, word(0x7ffffff0), "unmapped resource")
        if named:
            add(top + 16, word(5), "named resource entry without a name")
            add(top + (f.read(top + 16) & 0x7fffffff), b"\xff\xff", "outside the directory")
    # An empty error stands for any, where the surrounding bytes decide which.
    return [(p, value.hex(), error) for p, value, error in out]


def relocated(f):
    return f.directory(5)[0] != 0


def drop_relocation(f, out, address):
    """Drop the base relocation of a field. A fixed image has none."""
    if not relocated(f):
        return
    p, size = f.directory(5)
    stop = p + size
    while p < stop:
        page, size = f.read(p), f.read(p + 4)
        for q in range(p + 8, p + size, 2):
            if f.read(q, 2) >> 12 and page + (f.read(q, 2) & 4095) == address:
                out.append((f.at(q), b"\0\0", "has no base relocation"))
                return
        p += size
    raise SystemExit(f"no base relocation at {address:#x}")


def damage(replay, path, arch):
    """Reject each damaged copy, and survive a change to other bytes."""
    patches = damages(path, arch)
    f = File(path)
    spans = [f.directory(i) for i in (2, 3, 9, 10) if f.directory(i)[0]]
    if arch != "i386" and f.directory(3)[0]:
        # The first records too.
        spans.append((f.read(f.directory(3)[0] + (8 if arch == "x64" else 4)) & ~3, 256))
    named = len(patches)
    for start, size in spans:
        for a in range(start, start + size, size // 100 + 1):
            try:
                p = f.at(a)
            except SystemExit:
                continue
            patches += [(p, f"{f.data[p] ^ 1 << bit:02x}", "") for bit in (0, 7)]
    p = subprocess.run([replay, "--damage", path], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       input="".join(f"{p} {value}\n" for p, value, _ in patches))
    require(p.returncode == 0 and not p.stderr, f"{path}: {p.stderr}")
    lines = p.stdout.splitlines()
    require(len(lines) == len(patches), f"{path}: {len(lines)} answers for {len(patches)} changes")
    for (at, value, error), line in zip(patches[:named], lines):
        require(line.startswith("error ") and error in line,
                f"{path}: {value} at {at:#x} should give '{error}', but gives '{line}'")
    return named, len(patches) - named


def mingw(compiler, linker, args, out):
    """Run the link command of a MinGW compiler with another linker."""
    text = run([compiler, "-###", *args, "-o", out], env=dict(os.environ, LC_ALL="C")).stderr
    line = [s for s in text.splitlines() if "collect2" in s and s.startswith(" ")][-1]
    words = iter(shlex.split(line)[1:])
    command = [linker]
    for s in words:
        if s == "-plugin":
            next(words)
        elif not s.startswith("-plugin-opt"):
            command.append(s)
    run(command)


def images(work, tools):
    """Link every program with every linker. Gives names, machines and files."""
    jobs = []
    (work / "r.rc").write_text(RESOURCES)
    run(["llvm-rc", "/FO", work / "r.res", work / "r.rc"])
    (work / "f.c").write_text(FUNCTIONS)
    (work / "d.c").write_text(FLOATS)
    (work / "cxx.cc").write_text(CXX)
    for arch, source in (("x64", X64), ("arm64", ARM64), ("i386", I386)):
        target = f"--target={TRIPLES[arch]}-pc-windows-msvc"
        clang = [tools["clang"], target, "-c"]
        (work / f"{arch}.s").write_text(source)
        run([*clang, work / f"{arch}.s", "-o", work / f"{arch}.obj"])
        tables = [work / f"{arch}.obj", work / "r.res", "/guard:cf,longjmp,ehcont", *(["/safeseh"] if arch == "i386" else [])]
        # ARM64 images can always move.
        if arch != "arm64":
            jobs.append((f"{arch}-fixed", arch, [*tables, "/fixed"]))
        jobs += [(f"{arch}-tables", arch, tables), (f"{arch}-dll", arch, [*tables, "/dll", "/export:handler"]),
                 (f"{arch}-merged", arch, [*tables, "/merge:.pdata=.rdata", "/merge:.tls=.data"])]
        (work / f"{arch}.def").write_text(f"LIBRARY provider.dll\nEXPORTS\n Provided\n")
        run([tools["lld-link"], "/lib", f"/def:{work}/{arch}.def", f"/machine:{arch.replace('i386', 'x86')}", f"/out:{work}/{arch}.lib"])
        if arch == "i386":
            continue
        run([*clang, "-O1", work / "d.c", "-o", work / f"d-{arch}.obj"])
        for level in "02s":
            name = f"{arch}-functions-{level}"
            run([*clang, f"-O{level}", work / "f.c", "-o", work / f"{name}.obj"])
            jobs.append((name, arch, [work / f"{name}.obj", work / f"d-{arch}.obj"]))

    out = []
    links = []
    for name, arch, args in jobs:
        for linker in ("lld", "bald"):
            path = work / f"{name}-{linker}.exe"
            command = [tools[f"{linker}-link"], "/subsystem:console", "/nodefaultlib", "/entry:entry",
                       *args, work / f"{arch}.lib", f"/out:{path}"]
            links.append(lambda command=command: run(command))
            out.append((name, arch, path))
    for arch in ("x64", "i386"):
        prefix = f"{TRIPLES[arch]}-w64-mingw32"
        cxx, obj, res = f"{prefix}-g++", work / f"cxx-{arch}.o", work / f"r-{arch}.o"
        run([cxx, "-O1", "-c", work / "cxx.cc", "-o", obj])
        run([f"{prefix}-windres", work / "r.rc", res])
        for linker in ("lld", "bald", "gnu"):
            path = work / f"{arch}-cxx-{linker}.exe"
            program = f"{prefix}-ld" if linker == "gnu" else tools[f"{linker}-gnu"]
            links.append(lambda cxx=cxx, program=program, obj=obj, res=res, path=path:
                         mingw(cxx, program, ["-static", obj, res], path))
            out.append((f"{arch}-cxx", arch, path))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda link: link(), links))
    return out


def wine(path, dumped):
    """Ask Windows' own functions for each function and resource."""
    rows = [tuple(map(int, s.split()[1:])) for s in dumped if s.startswith("function ")]
    queries, answers = [], []
    for i, (start, stop) in enumerate(rows):
        for pc in {start, (start + stop) // 2, stop - 1}:
            queries.append(f"f {pc}")
            answers.append(f"f {pc} {start} {stop}")
        if stop < (rows[i + 1][0] if i + 1 < len(rows) else stop + 1):
            queries.append(f"f {stop}")
            answers.append(f"f {stop} 0 0")
    for s in dumped:
        if s.startswith("resource "):
            kind, name, language, address, size, _ = s.replace('"', "").split()[1:]
            queries.append(f"r {kind} {name} {language}")
            answers.append(f"r {kind} {name} {language} {address} {size}")
    queries.append("r 10 77 1033")
    answers.append("r 10 77 1033 0 0")
    p = subprocess.run(["wine", path], input="\n".join(queries) + "\n", text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, timeout=300, env=dict(os.environ, WINEDEBUG="-all"))
    lines = p.stdout.splitlines()
    require(p.returncode == 0 and lines[0] == "caught x3", f"{path} under Wine: {p.returncode} {lines[:3]} {p.stderr}")
    for theirs, ours in zip(lines[1:] + [""], answers + [""]):
        require(ours == theirs, f"{path}: Windows finds '{theirs}', the checker '{ours}'")
    return len(answers)


def special(work, tools, replay):
    """Files that llvm-readobj cannot judge, or that Windows cannot use."""
    (work / "names.res").write_bytes(named_resources(["b", "\ue000", "\U00010000", "a"]))
    for name, source in (("version2", VERSION_2), ("nested", NESTED)):
        (work / f"{name}.s").write_text(source)
        run([tools["clang"], "--target=x86_64-pc-windows-msvc", "-c", work / f"{name}.s", "-o", work / f"{name}.obj"])
    for linker in ("lld", "bald"):
        def check(name, *inputs):
            path = work / f"{name}-{linker}.exe"
            run([tools[f"{linker}-link"], "/subsystem:console", "/nodefaultlib", "/entry:entry", *inputs, f"/out:{path}"])
            p = subprocess.run([replay, path], encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            return p.stdout, p.stderr

        out, _ = check("version2", work / "version2.obj")
        require(out.splitlines()[1:] == ["record 2 1 0 0", "step 1 PeLink.X64.Step.epilogue 1",
                                         "step 0 PeLink.X64.Step.epilogue 0", "step 1 PeLink.X64.Step.push 3"], out)
        _, error = check("nested", work / "nested.obj")
        require("overlap or are out of order" in error, f"nested rows give '{error}'")
        # Windows compares UTF-16 units. LLD sorts by UTF-8, which puts
        # U+E000 before U+10000, so Windows would not find one of them.
        out, error = check("names", work / "version2.obj", work / "names.res")
        if linker == "lld":
            require("unordered resource directory" in error, f"LLD now sorts resource names: '{error}'")
        else:
            require(out.count("resource 10 ") == 4, f"Bald sorts resource names wrongly: {error}")
        print(f"{linker}: version 2 records, nested rows and resource names")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="link in this directory and keep the files")
    args = parser.parse_args()
    replay = Path(os.environ["LEAN_PATH"]) / "PeLinkRuntimeReplay"
    with tempfile.TemporaryDirectory() as temporary:
        work = args.keep or Path(temporary)
        work.mkdir(exist_ok=True)
        tools = {"clang": os.environ.get("CLANG", "clang")}
        for linker in ("lld", "bald"):
            linkers = Path(os.environ[f"{linker.upper()}_DIR"])
            tools |= {f"{linker}-link": linkers / "lld-link", f"{linker}-gnu": linkers / "ld.lld"}
        files = images(work, tools)
        special(work, tools, replay)

        def one(case):
            name, arch, path = case
            found = dump(replay, path, arch)
            wanted = expected(path, "llvm-readobj", arch)
            if "function" in "".join(found) and ".pdata" not in File(path).sections:
                # llvm-readobj finds the exception directory by section name.
                wanted = [s for s in dump(replay, Path(str(path).replace("merged", "tables")), arch)
                          if s.split()[0] in UNWIND] + wanted
            for ours, theirs in zip(found + [""], wanted + [""]):
                require(ours == theirs, f"{path}: the checker finds '{ours}', llvm-readobj '{theirs}'")
            rejected, survived = damage(replay, path, arch)
            line = f"{path.name}: {len(found)} facts, {rejected} damaged copies rejected, {survived} other changes"
            if name == "x64-cxx":
                line += f", {wine(path, found)} searches under Wine"
            return line

        def attempt(case):
            try:
                return one(case)
            except SystemExit as e:
                return e

        # Wine starts one server for all of them.
        subprocess.run(["wineboot", "--init"], env=dict(os.environ, WINEDEBUG="-all"), check=True,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        failed = False
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for line in pool.map(attempt, files):
                failed |= isinstance(line, SystemExit)
                print(line, flush=True)
        require(not failed, "failed")


if __name__ == "__main__":
    main()
