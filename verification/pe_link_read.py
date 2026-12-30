#!/usr/bin/env python3
"""Compare the Lean COFF reader with llvm-readobj.

Reads every MinGW library installed, objects from Clang for three
machines, import libraries from llvm-dlltool, LLD and Bald, and files
damaged on purpose.
"""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

READER = Path(os.environ["LEAN_PATH"]) / "PeLinkReadReplay"
LINKERS = [Path(os.environ[name]) / "lld-link" for name in ("LLD_DIR", "BALD_DIR")]
CLANG = os.environ.get("CLANG", "clang")
COMDAT = 0x1000


def llvm(tool):
    found = shutil.which(tool) or next((str(p) for p in sorted(Path("/usr/lib").glob(f"llvm-*/bin/{tool}"))), None)
    if not found:
        sys.exit(f"{tool} is needed")
    return found


READOBJ = llvm("llvm-readobj")
MACHINES = {"0x0": "-", "0x14C": "i386", "0x8664": "x64", "0xAA64": "arm64"}
# How readobj ends a line that names a section or symbol.
NUMBER = r" \((-?\d+)\)\n"
SECTION = re.compile(
    r"    Name: (.*) \([0-9A-F ]*\)\n    VirtualSize: (\w+)\n    VirtualAddress: 0x0\n    RawDataSize: (\d+)\n"
    r"    PointerToRawData: (\w+)\n(?:    .*\n)*?    Characteristics \[ \((\w+)\)")
RELOCATIONS = re.compile(r"  Section \((\d+)\) .* \{\n((?:    .*\n)*)  \}\n")
RELOCATION = re.compile(r"Offset: (\w+)\n      Type: .* \((\d+)\)\n      Symbol: .*\n      SymbolIndex: (\d+)\n")
SYMBOL = re.compile(
    r"  Symbol \{\n    Name: (.*)\n    Value: (\d+)\n    Section: .*" + NUMBER +
    r"    BaseType: .*\n    ComplexType: .* \((\w+)\)\n    StorageClass: .* \((\w+)\)\n    AuxSymbolCount: (\d+)\n"
    r"((?:    .*\n)*)  \}\n")
DEFINITION = re.compile(r"      Checksum: (\w+)\n      Number: (\d+)\n      Selection: .*?(\w+)\)?\n")
WEAK = re.compile(r"      Linked: .*" + NUMBER + r"      Search: .* \((\w+)\)")


def number(text):
    return int(text, 0)


def expect_object(text, data):
    """What the Lean reader should print for an object, given readobj's text."""
    machine = MACHINES[re.search(r"  Machine: \w+ \((\w+)\)", text)[1]]
    head, _, rest = text.partition("\nRelocations [\n")
    relocations, _, symbols = rest.partition("\nSymbols [\n")

    rows, index, place = [], {}, 0
    for match in SYMBOL.finditer(symbols):
        index[place] = len(rows)
        rows.append(match.groups())
        place += 1 + int(match[6])
    assert len(rows) == symbols.count("  Symbol {\n")

    sections = [m.groups() for m in SECTION.finditer(head)]
    assert len(sections) == head.count("  Section {\n")
    fixups = {}
    for match in RELOCATIONS.finditer(relocations):
        found = RELOCATION.findall(match[2])
        assert len(found) == match[2].count("Relocation {")
        lines = fixups[int(match[1])] = []
        for offset, kind, target in found:
            lines.append(f"R {number(offset)} {kind} {index[int(target)]} 0")
    comdats, features, extra, printed = {}, 0, [], []
    for k, (name, value, sect, complex_type, storage, aux, more) in enumerate(rows):
        sect, storage, value = int(sect), number(storage), int(value)
        if sect > 0 and number(sections[sect - 1][4]) & COMDAT:
            if sect not in comdats:
                if storage == 3 and int(aux):
                    checksum, parent, choice = DEFINITION.search(more).groups()
                    # readobj prints the parent only for associative sections.
                    choice = f"5:{int(parent) - 1}" if number(choice) == 5 else str(number(choice))
                    comdats[sect] = [choice, "-", number(checksum)]
            elif comdats[sect][1] == "-" and not comdats[sect][0].startswith("5"):
                comdats[sect][1] = k
        if storage == 104 and sect == 0:
            where = len(sections) + len(extra)
            flags = value & ~0x1F00000 if value else 0xC0000040
            align = 1 if value & 8 else 1 << (value >> 20 & 15 | 3) - 1
            extra.append(f"S {flags} {align} 0 0 1 - {name[:8]}")
            value = 0
        elif sect > 0:
            where = sect - 1
        else:
            where = {0: "common" if storage == 2 and value else "undefined", -1: "absolute", -2: "debug"}[sect]
        if sect == -1 and name == "@feat.00":
            features = value
        weak = "-"
        if storage == 105:
            fallback, search = WEAK.search(more).groups()
            weak = f"{index[int(fallback)]},{number(search)}"
        printed.append(f"Y {where} {value} {storage} {'true' if complex_type == '0x2' else 'false'} {weak} {name}")

    lines, directives = [f"O {machine} {features}"], []
    for k, (name, virtual, size, start, flags) in enumerate(sections, 1):
        flags, size, start = number(flags), int(size), number(start)
        code = flags >> 20 & 15
        align = 1 if flags & 8 else 1 << code - 1 if code else "-"
        contents = b"" if flags & 0x80 or not start else data[start:start + size]
        if flags & 0x80:
            size = max(size, number(virtual))
        comdat = ",".join(map(str, comdats[k])) if k in comdats else "-"
        lines.append(f"S {flags & ~0xF00000} {align} {size} {len(contents)} {zlib.adler32(contents)} {comdat} {name}")
        lines += fixups.get(k, [])
        if name == ".drectve":
            directives.append(f"D {list(contents)}")
    return lines + extra + printed + directives


def expect_import(text, data):
    machine = {"i386": "i386", "x86-64": "x64", "ARM64": "arm64"}[re.search(r"import-file-(.*)", text)[1]]
    kind = re.search(r"Type: (.*)", text)[1]
    symbol = re.search(r"Symbol: __imp_(.*)", text)[1]
    # readobj does not print the library's name or the hint.
    library = data[20:].split(b"\0")[1].decode("latin-1")
    hint = struct.unpack_from("<H", data, 16)[0]
    exported = re.search(r"Export name: (.*)", text)
    source = f"named {hint} {exported[1]}" if exported else f"ordinal {hint}"
    return [f"I {machine} {kind} {library} {symbol} {source}"]


def members(data):
    """Contents of each archive member that readobj reports, in order."""
    if data[:8] != b"!<arch>\n":
        return [data]
    found, at = [], 8
    while at < len(data):
        name, size = data[at:at + 16].rstrip(), int(data[at + 48:at + 58])
        if name not in (b"/", b"//"):
            found.append(data[at + 60:at + 60 + size])
        at += 60 + size + size % 2
    return found


def compare(path):
    data = members(Path(path).read_bytes())
    ran = subprocess.run([READER, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if ran.returncode:
        raise AssertionError(ran.stderr.decode())
    ours = ran.stdout.decode().split("\nF ") if ran.stdout else []
    theirs = subprocess.run([READOBJ, "--file-header", "--sections", "--relocs", "--expand-relocs", "--symbols", path],
                            check=True, stdout=subprocess.PIPE).stdout.decode("latin-1")
    theirs = re.split(r"^\n?File: ", theirs, flags=re.MULTILINE)[1:]
    assert len(ours) == len(theirs) == len(data), (path, len(ours), len(theirs), len(data))
    imports = 0
    for mine, text, contents in zip(ours, theirs, data):
        short = "COFF-import-file" in text
        imports += short
        lines = (expect_import if short else expect_object)(text, contents)
        name, *got = mine.rstrip("\n").split("\n")
        if got != lines:
            pairs = [(a, b) for a, b in zip(got, lines) if a != b][:5]
            raise AssertionError(f"{path} {name}: {len(got)} and {len(lines)} lines; Lean, readobj: {pairs}")
    return len(data), imports


def run(*command, **options):
    subprocess.run(command, check=True, **options)


def installed():
    """One path for each different library, largest first."""
    found = {}
    for root in ("/usr/lib/gcc", "/usr/x86_64-w64-mingw32", "/usr/i686-w64-mingw32", "/usr/aarch64-w64-mingw32"):
        for path in sorted(Path(root).rglob("*.a")) + sorted(Path(root).rglob("*.o")):
            # GCC's plugin directory holds a library for the host.
            if "mingw32" in str(path) and path.parent.name != "plugin":
                found.setdefault(hashlib.sha256(path.read_bytes()).digest(), path)
    return sorted(found.values(), key=lambda p: -p.stat().st_size)


CXX = """
template<class T> T f(T x) { static T n; return n += x; }
struct S { virtual ~S(); virtual int v(); }; S::~S() {} int S::v() { return 1; }
__declspec(selectany) int any = 3; thread_local int t; int zero;
extern "C" __attribute__((weak)) int weak() { return 1; }
extern "C" __attribute__((weak)) int missing();
extern "C" int other(int);
__declspec(dllexport) int entry(int x) {
  return f(x) + other(x) + t + weak() + f(1.5) + any + zero + (missing ? missing() : 0) + S().v();
}
"""
DEF = "LIBRARY some.dll\nEXPORTS\nplain\nbyordinal @7 NONAME\nvariable DATA\nfixed CONSTANT\ndecorated@8\n"


def build(work):
    """Objects and libraries that the installed ones do not cover."""
    (work / "a.cpp").write_text(CXX)
    (work / "c.c").write_text("int tentative; int array[100]; int g(void) { return tentative + array[1]; }")
    (work / "e.def").write_text(DEF)
    # More relocations than a header can count, and more sections than an
    # ordinary object can number.
    (work / "many.s").write_text(".data\n.rept 70000\n.long x@IMGREL\n.endr\n")
    (work / "wide.s").write_text("".join(
        f'.section .text$f{i},"xr",discard,f{i}\n.globl f{i}\nf{i}: ret\n'
        f'.section .xdata$f{i},"dr",associative,f{i}\n.long f{i}@IMGREL\n' for i in range(33000)))
    made, jobs = [], []
    for arch in ("x86_64", "i686", "aarch64"):
        for system in ("windows-msvc", "windows-gnu"):
            for source, flags in (("a.cpp", ["-O1", "-g"]), ("a.cpp", ["-O0", "-ffunction-sections"]),
                                  ("c.c", ["-fcommon"])):
                out = work / f"{len(made)}.obj"
                jobs.append([CLANG, f"--target={arch}-{system}", "-c", *flags, work / source, "-o", out])
                made.append(out)
    for source, name in (("many.s", "many.obj"), ("wide.s", "wide.obj")):
        jobs.append([CLANG, "--target=x86_64-windows-gnu", "-c", work / source, "-o", work / name])
        made.append(work / name)
    for machine in ("i386", "i386:x86-64", "arm64"):
        out = work / f"import{len(made)}.lib"
        jobs.append([llvm("llvm-dlltool"), "-m", machine, "-d", work / "e.def", "-l", out])
        made.append(out)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda job: run(*job), jobs))
    # Both linkers must describe a DLL alike in its import library.
    for arch, flags in (("x86_64", ["/noentry"]), ("i686", ["/noentry", "/safeseh:no"]), ("aarch64", ["/noentry"])):
        run(CLANG, f"--target={arch}-windows-msvc", "-c", work / "c.c", "-o", work / "dll.obj")
        found = []
        for k, linker in enumerate(LINKERS):
            out = work / f"{arch}{k}.lib"
            run(linker, "/dll", *flags, "/export:g", "/export:array,DATA", "/export:other=g,@7,NONAME",
                f"/out:{work}/some.dll", f"/implib:{out}", work / "dll.obj", stdout=subprocess.DEVNULL)
            text = subprocess.run([READER, out], check=True, stdout=subprocess.PIPE, text=True).stdout
            found.append(sorted(line for line in text.split("\n") if line.startswith("I ")))
            made.append(out)
        assert len(found[0]) == 3 and found[0] == found[1], found
    assert (work / "wide.obj").read_bytes()[:4] == b"\0\0\xff\xff"
    return made


def coff(sections=(), symbols=(), machine=0x8664, strings=b""):
    """An object from (name, flags, data, relocations) and raw symbol rows."""
    at = 20 + 40 * len(sections)
    headers, body = b"", b""
    for name, flags, data, relocations in sections:
        start = at + len(body)
        body += data + b"".join(struct.pack("<IIH", *r) for r in relocations)
        headers += struct.pack("<8sIIIIIIHHI", name, 0, 0, len(data), start if data else 0,
                               start + len(data) if relocations else 0, 0, len(relocations), 0, flags)
    return (struct.pack("<HHIIIHH", machine, len(sections), 0, at + len(body), len(symbols), 0, 0) + headers + body
            + b"".join(symbols) + struct.pack("<I", 4 + len(strings)) + strings)


def symbol(name, value=0, sect=0, kind=0, storage=2, aux=0):
    return struct.pack("<8sIhHBB", name, value, sect, kind, storage, aux)


def definition(choice, other=0):
    return struct.pack("<IHHIHBxH", 4, 0, 0, 0, other, choice, 0).ljust(18, b"\0")


def record(names, kind=4, machine=0x8664, version=0):
    return struct.pack("<HHHHIIHH", 0, 0xFFFF, version, machine, 0, len(names), 5, kind) + names


def archive(*entries):
    return b"!<arch>\n" + b"".join(
        b"%-16s%-32s%-10d`\n" % (name, b"", len(data)) + data + b"\n" * (len(data) % 2) for name, data in entries)


TEXT, GROUP = 0x60300020, 0x60301020
MAIN = symbol(b"main", sect=1)


def handmade(work):
    """Files no installed tool writes, with a line that must be printed."""
    plain = coff([(b".text", TEXT, b"\xc3", [])], [MAIN])
    (work / "thin.o").write_bytes(plain)
    return {
        "thin": (archive((b"thin.o/", b"")).replace(b"!<arch>", b"!<thin>"), "/thin.o\n"),
        "declared": (coff([], [symbol(b".idata$6", 0xC0000040, 0, 0, 104)]), "S 3221225536 4 0 0 1 - .idata$6"),
        "declared and aligned": (coff([], [symbol(b".data$a", 0xC1500040, 0, 0, 104)]), "S 3221225536 64 0 0 1 - .data$a"),
        "pair": (coff([(b".text", TEXT, bytes(8), [(4, 0, 14), (4, 0xFFFFFFFE, 15)])], [MAIN]), "R 4 14 0 -2"),
        "base64": (coff([(b"//AAAAAE", TEXT, b"\xc3", [])], strings=b".text$long\0"), ".text$long"),
        "neutral": (coff([], [MAIN[:12] + b"\0\0" + MAIN[14:]], machine=0), "O - 0"),
        "highest": (coff([], [symbol(b"@feat.00", 17, -1, 0, 3)]), "O x64 17"),
        "no align": (coff([(b".idata$5", 0xC0000040, bytes(8), [])], machine=0x14C), "S 3221225536 - 8 8"),
        "nopad": (coff([(b".text", 0x60000028, b"\xc3", [])]), "S 1610612776 1 1 1"),
        "undecorate": (record(b"_f@8\0k.dll\0", 12, 0x14C), "I i386 code k.dll _f@8 named 5 f\n"),
        "export as": (record(b"f\0k.dll\0g\0", 16), "I x64 code k.dll f named 5 g\n"),
        "microsoft names": (archive((b"/", b"\0" * 4), (b"/", b"\0" * 8), (b"//", b"first.obj\0second.obj\0"),
                                    (b"/10", plain)), "(second.obj)\n"),
        "bsd names": (archive((b"#1/8", b"long.o\0\0" + plain)), "(long.o)\n"),
        "bitcode member": (archive((b"a.o/", b"BC\xc0\xde" + bytes(20)), (b"b.o/", plain)), "X LLVM bitcode"),
    }


def damaged():
    """Files that must be rejected, with part of the reason."""
    plain = coff([(b".text", TEXT, b"\xc3", [])], [MAIN])
    text = [(b".text", TEXT, bytes(8), [])]
    group = [(b".text", GROUP, bytes(8), [])]
    static = symbol(b".text", 0, 1, 0, 3, 1)
    weak = symbol(b"w", storage=105, aux=1)

    def patched(at, value, data=plain):
        return data[:at] + value + data[at + len(value):]

    cases = {
        "empty": (b"", "not a COFF object"),
        "image": (b"MZ" + bytes(100), "misplaced PE header"),
        "resource": (bytes([0, 0, 0, 0, 32, 0, 0, 0, 255, 255, 0, 0, 255, 255, 0, 0]) + bytes(16), "resource"),
        "bitcode": (b"BC\xc0\xde" + bytes(20), "bitcode"),
        "gl": (record(b"", version=1) + bytes(60), "/GL"),
        "thin": (archive((b"gone.o/", b"")).replace(b"!<arch>", b"!<thin>"), "gone.o"),
        "sections": (patched(2, b"\xff\xfe"), "truncated section headers"),
        "table": (patched(8, struct.pack("<I", 10 ** 6)), "truncated symbol table"),
        "table in headers": (patched(8, struct.pack("<I", 30)), "overlaps the headers"),
        "string size": (coff([(b"/4", TEXT, b"", [])], strings=b"x\0")[:-2], "truncated string table"),
        "string offset": (coff([(b"/99", TEXT, b"", [])], strings=b"x\0"), "out of range"),
        "string end": (coff([(b"/4", TEXT, b"", [])], strings=b"xyz"), "unterminated"),
        "section name": (coff([(b"/4z", TEXT, b"", [])]), "bad section name"),
        "alignment": (coff([(b".text", 0x60F00020, b"", [])]), "unknown section alignment"),
        "data": (patched(36, struct.pack("<I", 10 ** 6)), "truncated data"),
        "address": (patched(32, b"\1"), "nonzero address"),
        "section number": (coff(text, [symbol(b"f", sect=2)]), "no section 2"),
        "negative section": (coff(text, [symbol(b"f", sect=-3)]), "bad section number"),
        "auxiliary count": (coff(text, [symbol(b"f", sect=1, aux=1)]), "truncated auxiliary"),
        "target": (coff([(b".text", TEXT, bytes(8), [(0, 1, 4)])], [MAIN]), "row 1"),
        "auxiliary target": (coff([(b".text", TEXT, bytes(8), [(0, 1, 4)])], [static, definition(0)]), "row 1"),
        "offset": (coff([(b".text", TEXT, bytes(8), [(9, 0, 4)])], [MAIN]), "inconsistent"),
        "lone pair": (coff([(b".text", TEXT, bytes(8), [(0, 0, 4), (0, 0, 15)])], [MAIN]), "PAIR"),
        "first pair": (coff([(b".text", TEXT, bytes(8), [(0, 0, 15)])], [MAIN]), "PAIR"),
        "extended": (coff([(b".text", TEXT | 0x1000000, bytes(8), [(0, 0, 4)])], [MAIN]), "extended"),
        "selection": (coff(group, [static, definition(9)]), "unknown COMDAT selection 9"),
        "no parent": (coff(group, [static, definition(5)]), "without a parent"),
        "bad parent": (coff(group, [static, definition(5, 2)]), "inconsistent"),
        "weak": (coff(text, [symbol(b"w", storage=105)]), "without a fallback"),
        "fallback": (coff(text, [weak, struct.pack("<II", 7, 3).ljust(18, b"\0")]), "row 7"),
        "import type": (record(b"f\0k.dll\0", 7), "unknown import type"),
        "import name": (record(b"f\0k.dll\0", 20), "unknown import name type"),
        "import flags": (record(b"f\0k.dll\0", 36), "unknown import record flags"),
        "import end": (record(b"f\0k.dll"), "import record"),
        "import size": (record(b"f\0k.dll\0")[:-1], "truncated data"),
        "import empty": (record(b"f\0\0"), "empty name"),
        "export missing": (record(b"f\0k.dll\0", 16), "without its export name"),
        "import machine": (record(b"f\0k.dll\0", machine=0x1C4), "unsupported machine"),
        "member size": (archive((b"a.o/", plain))[:-20], "truncated data"),
        "member name": (archive((b"/9", plain)), "missing long archive names"),
        "member": (archive((b"a.o/", coff(text, [symbol(b"f", sect=2)]))), "(a.o)"),
    }
    return cases


def check_edited(work):
    def check(item):
        (kind, name), (data, wanted) = item
        path = work / f"{kind}-{name}"
        path.write_bytes(data)
        ran = subprocess.run([READER, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        text = (ran.stderr if kind == "bad" else ran.stdout).decode()
        if ran.returncode != (kind == "bad") or wanted not in text:
            raise AssertionError(f"{kind} {name}: exit {ran.returncode}\n{ran.stdout.decode()}{ran.stderr.decode()}")

    cases = {("bad", k): v for k, v in damaged().items()} | {("good", k): v for k, v in handmade(work).items()}
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(check, cases.items()))
    print(f"{len(cases)} files made by hand")


def main():
    if len(sys.argv) > 1:
        # A worker process, as Python threads would not share the parsing.
        print(*map(sum, zip(*map(compare, sys.argv[1:]))))
        return
    libraries = installed()
    if not libraries:
        sys.exit("the MinGW libraries are needed")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        paths = [*build(work), *libraries]
        shares = [paths[k::16] for k in range(16)]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            done = list(pool.map(lambda share: subprocess.run([sys.executable, __file__, *share],
                                                              text=True, stdout=subprocess.PIPE), shares))
        if any(d.returncode for d in done):
            sys.exit("the readers differ")
        files, imports = map(sum, zip(*(map(int, d.stdout.split()) for d in done)))
        print(f"{len(paths)} files: {files} members, {imports} of them import records")
        check_edited(work)


if __name__ == "__main__":
    main()
