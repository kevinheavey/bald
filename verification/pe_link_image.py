#!/usr/bin/env python3
"""Check finished PE files from LLD and Bald with PeLinkImageReplay.

What it finds in each file is compared with llvm-readobj. MinGW's own DLLs
are compared too, as examples from GNU ld. Damaged copies must be refused,
or be seen to say something else."""
import itertools
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

REPLAY = Path(os.environ["LEAN_PATH"], "PeLinkImageReplay")
LINKERS = {"LLD": Path(os.environ["LLD_DIR"]), "Bald": Path(os.environ["BALD_DIR"])}
MACHINES = {"x64": "x86_64", "arm64": "aarch64", "i386": "i686"}
DLL = """
int value = 5, *pointer = &value;
__declspec(dllexport) int put(int x) { return x + *pointer; }
__declspec(dllexport) int later(int x) { return x + 1; }
int hidden(void) { return 4; }
"""
APP = """
__declspec(dllimport) int put(int), hidden(void), later(int);
int zeros[5000], value = 3;
/* Relocations on two pages. */
int *near = &value;
struct { char gap[4096]; int *far; } spread = {{1}, &value};
int start(void) { return put(*near) + hidden() + later(*spread.far) + zeros[4]; }
#ifdef __i386__
int __stdcall __delayLoadHelper2(void *a, void *b) { return 0; }
#else
int __delayLoadHelper2(void *a, void *b) { return 0; }
#endif
"""


def run(*args):
    return subprocess.run([str(a) for a in args], check=True, stdout=subprocess.PIPE, text=True).stdout


def inspect(paths):
    """The checker's answer for each file."""
    return [json.loads(line) for line in run(REPLAY, *paths).splitlines()]


def number(text):
    return int(re.match(r"0x[0-9A-Fa-f]+|\d+", text)[0], 0)


def blocks(text, title):
    """The lines of each `title { ... }` or `title [ ... ]` that llvm-readobj prints."""
    for m in re.finditer(rf"^( *){title} [{{[]\n(.*?)^\1[}}\]]", text, re.MULTILINE | re.DOTALL):
        yield m[2]


def fields(text):
    return dict(re.findall(r"^ *(\w+): ?(.*)$", text, re.MULTILINE))


def expected(path):
    """What llvm-readobj finds, in the shape of the checker's answer."""
    text = run("llvm-readobj", "--file-headers", "--sections", "--coff-imports", "--coff-exports",
               "--coff-basereloc", path)
    flags = [int(x, 16) for x in re.findall(r"Characteristics \[ \(0x(\w+)\)", text)]
    head = fields(next(blocks(text, "ImageOptionalHeader")))
    directories = fields(next(blocks(text, "DataDirectory")))
    values = [number(v) for v in directories.values()]
    out = {
        "machine": int(re.search(r"Machine: \w+ \(0x(\w+)\)", text)[1], 16), "library": bool(flags[0] & 0x2000),
        "base": number(head["ImageBase"]), "entry": number(head["AddressOfEntryPoint"]) or None,
        "subsystem": int(re.search(r"Subsystem: \w+ \(0x(\w+)\)", text)[1], 16),
        "characteristics": flags[0], "protections": flags[1], "imageSize": number(head["SizeOfImage"]),
        "headerSize": number(head["SizeOfHeaders"]), "sectionAlign": number(head["SectionAlignment"]),
        "fileAlign": number(head["FileAlignment"]),
        "stack": [number(head["SizeOfStackReserve"]), number(head["SizeOfStackCommit"])],
        "heap": [number(head["SizeOfHeapReserve"]), number(head["SizeOfHeapCommit"])],
        "directories": [list(p) for p in itertools.batched(values, 2)][:number(head["NumberOfRvaAndSize"])],
        "regions": [], "handles": [], "imports": [], "exports": [], "relocations": [],
    }
    for block in blocks(next(blocks(text, "Sections")), "Section"):
        f, flag = fields(block), int(re.search(r"Characteristics \[ \(0x(\w+)\)", block)[1], 16)
        # The loader's view has the eight bytes of the row, not the long name.
        name = bytes.fromhex(re.search(r"\(([0-9A-F ]+)\)", f["Name"])[1]).split(b"\0")[0].decode()
        out["regions"].append([name, number(f["VirtualAddress"]), number(f["VirtualSize"]),
                               number(f["PointerToRawData"]), number(f["RawDataSize"]), *(flag >> i & 1 for i in (30, 31, 29))])
    width = 4 if out["machine"] == 0x14c else 8
    for title in ("Import", "DelayImport"):
        # llvm-readobj also calls each symbol of a delayed import `Import`.
        for block in re.findall(rf"^{title} {{\n(.*?)^}}", text, re.MULTILINE | re.DOTALL):
            table = number(fields(block)["ImportAddressTable" if title == "DelayImport" else "ImportAddressTableRVA"])
            names = [[name, int(n)] if name else [int(n)] for name, n in re.findall(r"Symbol: (\S*) ?\((\d+)\)", block)]
            if title == "DelayImport":
                out["handles"].append(number(fields(block)["ModuleHandle"]))
            out["imports"].append([re.search("Name: (.*)", block)[1], title == "DelayImport",
                                   [[table + width * i, name] for i, name in enumerate(names)]])
    for block in blocks(text, "Export"):
        f = fields(block)
        # Names of one place are separate entries here.
        row = [int(f["Ordinal"]), [f["Name"]] if f["Name"] else [], f.get("ForwardedTo") or number(f["RVA"])]
        if out["exports"] and out["exports"][-1][0] == row[0]:
            out["exports"][-1][1] += row[1]
        else:
            out["exports"].append(row)
    kinds = {"HIGHLOW": 3, "DIR64": 10}
    for kind, address in re.findall(r"Type: (\w+)\n\s*Address: 0x(\w+)", text):
        if kind != "ABSOLUTE":
            out["relocations"].append([int(address, 16), kinds[kind]])
    return out


def link(directory, *args):
    run(directory / "lld-link", "/nologo", "/nodefaultlib", *args)


def build(work, who, directory, machine):
    """Link one of each kind of file."""
    out = work / f"{who}-{machine}"
    out.mkdir()
    for name, source in (("dll", DLL), ("app", APP)):
        (out / f"{name}.c").write_text(source)
        run("clang", f"--target={MACHINES[machine]}-pc-windows-msvc", "-O1", "-c", out / f"{name}.c", "-o", out / f"{name}.o")
    # A second DLL, so that an image has both kinds of import.
    for name in ("one", "two"):
        link(directory, "/dll", "/noentry", out / "dll.o", f"/out:{out / name}.dll", f"/implib:{out / name}.lib",
             "/export:hidden,@7,NONAME", "/export:alias=put", "/export:away=other.thing", "/export:value,DATA")
    program = ["/entry:start", "/subsystem:console", out / "app.o"]
    # The first library with a symbol wins, so `later` needs one that lacks the others.
    (out / "late.def").write_text("LIBRARY two.dll\nEXPORTS\n later\n")
    (out / "early.def").write_text("LIBRARY one.dll\nEXPORTS\n put\n hidden @7 NONAME\n")
    tool = {"x64": "i386:x86-64", "arm64": "arm64", "i386": "i386"}[machine]
    for name in ("late", "early"):
        run("llvm-dlltool", "-m", tool, "-d", out / f"{name}.def", "-l", out / f"{name}.lib")
    both = [*program, out / "late.lib", out / "early.lib"]
    link(directory, *both, f"/out:{out / 'plain.exe'}")
    link(directory, *both, "/delayload:two.dll", f"/out:{out / 'delay.exe'}")
    link(directory, *both, "/delayload:two.dll", "/delayload:one.dll", "/release", "/debug", f"/pdb:{out / 'all.pdb'}",
         f"/out:{out / 'all.exe'}")
    files = [out / "one.dll", out / "plain.exe", out / "delay.exe", out / "all.exe"]
    if machine != "arm64":
        link(directory, *both, "/fixed", f"/out:{out / 'fixed.exe'}")
        files.append(out / "fixed.exe")
    return files


class Image:
    """Positions in a file, for damaging it."""

    def __init__(self, path, view):
        self.data = path.read_bytes()
        self.view = view
        self.pe = struct.unpack_from("<I", self.data, 60)[0]
        self.optional = self.pe + 24
        self.width = 4 if view["machine"] == 0x14c else 8
        self.directories = self.optional + 80 + 4 * self.width
        self.sections = self.optional + struct.unpack_from("<H", self.data, self.pe + 20)[0]

    def at(self, address):
        for _, start, size, offset, *_ in self.view["regions"]:
            if start <= address < start + size:
                return offset + address - start
        raise ValueError(address)

    def table(self, i):
        return self.at(self.view["directories"][i][0])

    def get(self, p, n=4):
        return int.from_bytes(self.data[p:p + n], "little")

    def put(self, p, value, n=4):
        return self.data[:p] + (value % 256**n).to_bytes(n, "little") + self.data[p + n:]


def damage(dll, app):
    """Broken copies of a DLL and of a program with both kinds of import,
    each with the reason the checker should give."""
    o, w = app.optional, app.width
    header = [
        (0, 0, 2, "no DOS signature"), (60, app.pe + 2, 4, "misplaced PE header"), (app.pe, 0, 4, "PE signature"),
        (app.pe + 4, 0x1c0, 2, "unsupported machine"), (o, 0x107, 2, "address width"),
        (app.pe + 20, 100, 2, "do not fit in the optional header"), (app.pe + 22, 0, 2, "not marked executable"),
        (app.pe + 6, 90, 2, "section table does not fit"), (o + 52, 1, 4, "reserved header field"),
        (o + 64, 1234, 4, "wrong checksum"), (app.pe + 12, len(app.data), 4, "symbol table"),
        (o + 32, 0x1800, 4, "alignment"), (o + 60, app.view["headerSize"] + 1, 4, "size of the headers"),
        (o + 56, app.view["imageSize"] + 4096, 4, "image size"), (o + 32 - w, app.view["base"] + 4096, w, "image base"),
        (o + 16, app.view["regions"][1][1], 4, "executable memory"), (o + 16, 0, 4, "without an entry point"),
        (o + 72 + w, app.view["stack"][0] + 1, w, "committed"),
        (app.sections + 40 + 12, app.view["regions"][1][1] + 4096, 4, "sections are"),
        (app.sections + 40 + 20, app.view["regions"][0][3], 4, "share part of the file"),
        (app.sections + 40 + 20, len(app.data), 4, "misplaced"),
        (app.directories + 8, app.view["imageSize"], 4, "not in one section"),
        (app.directories + 8 * 11, 4096, 4, "a directory is reserved"),
    ]
    cases = [(app.put(p, value, n), reason) for p, value, n, reason in header]
    cases.append((app.data[:-512], "misplaced"))

    row = app.table(1)
    lookup, slots = app.at(app.get(row)), app.get(row + 16)
    text = app.view["regions"][0][1]
    cases += [
        (app.put(row + 4, 1), "bound ahead of time"), (app.put(row + 12, app.view["imageSize"]), "outside every section"),
        (app.put(row + 16, text), "cannot write an import address"),
        (app.put(lookup, 2**(8 * w - 1) + 2**20, w), "stray bits"), (app.put(lookup, app.view["imageSize"], w), "import name"),
        (app.put(app.directories + 12, 20), "library name"),
    ]
    late = app.table(13)
    table = app.get(late + 12)
    cases += [
        (app.put(late, 0), "relative addresses"), (app.put(late + 8, text), "handle"),
        (app.put(late + 12, slots), "writable pointer to code"), (app.put(late + 8, table), "handle"),
        (app.put(app.at(table), app.view["base"] + app.view["regions"][1][1], w), "writable pointer to code"),
    ]
    blocks_ = app.table(5)
    size = app.get(blocks_ + 4)
    entry = app.get(blocks_ + 8, 2)
    # The entry for the first delayed slot, and one that holds something else.
    places = {a: i for i, (a, _) in enumerate(app.view["relocations"])}
    assert table in places
    late_entry = next(p for p in range(blocks_, blocks_ + app.view["directories"][5][1], 2)
                      if app.get(p, 2) == entry // 4096 * 4096 + table % 4096)
    cases += [
        (app.put(blocks_, app.get(blocks_) + 4), "start at a page"), (app.put(blocks_ + 4, 2), "bad size"),
        (app.put(blocks_ + 4, size + 2**16), "bad size"), (app.put(blocks_ + 8, entry ^ 0x1000, 2), "wrong type"),
        (app.put(late_entry, 0, 2), "not rebased"), (app.put(app.pe + 22, app.get(app.pe + 22, 2) | 1, 2), "asks to be moved"),
        (app.put(blocks_ + 10, entry + 1, 2), "overlap"),
    ]

    d = dll.table(0)
    names, places = dll.at(dll.get(d + 32)), dll.at(dll.get(d + 36))
    addresses = dll.at(dll.get(d + 28))
    swapped = bytearray(dll.data)
    swapped[names:names + 8] = dll.data[names + 4:names + 8] + dll.data[names:names + 4]
    forward = next(dll.at(dll.get(addresses + 4 * i)) for i in range(dll.get(d + 20))
                   if 0 <= dll.get(addresses + 4 * i) - dll.view["directories"][0][0] < dll.view["directories"][0][1])
    cases += [
        (bytes(swapped), "not sorted"), (dll.put(places, dll.get(d + 20), 2), "no address"),
        (dll.put(d + 16, 65535), "too many exports"), (dll.put(addresses, dll.view["imageSize"]), "outside every section"),
        (dll.put(d + 12, 0), "name of the DLL"), (dll.put(dll.data.index(b".", forward), ord("_"), 1), "names no DLL"),
        (dll.put(d + 20, 2**24), "too many exports"),
    ]
    return cases


def ignored(image):
    """Header bytes that the loader does not use and the checker does not report."""
    pe, o, w = image.pe, image.optional, image.width
    ranges = [
        (2, 60), (64, pe),                # the rest of the DOS program
        (pe + 8, pe + 20),                # time stamp, and symbols for debuggers
        (o + 2, o + 16), (o + 20, o + 32 - w),  # linker version, sizes and starts of code and data
        (o + 40, o + 52),                 # versions
    ]
    for i in range(len(image.view["regions"])):
        # Relocations and line numbers of objects, and flags the loader ignores.
        row = image.sections + 40 * i
        ranges += [(row + 24, row + 40), (row + len(image.view["regions"][i][0]) + 1, row + 8)]
    if image.view["directories"][5][1]:
        # Offsets of padding entries.
        p, stop = image.table(5), image.table(5) + image.view["directories"][5][1]
        while p < stop:
            following = p + image.get(p + 4)
            ranges += [(q, q + 1) for q in range(p + 8, following, 2) if image.get(q, 2) == 0]
            p = following
    if image.view["directories"][0][1]:
        ranges += [(image.table(0), image.table(0) + 12)]    # flags, time stamp and version
    for i, step, parts in ((1, 20, ((8, 12),)), (13, 32, ((20, 28),))):
        start, size = image.view["directories"][i]
        if size:
            # A chain for bound imports, or tables that only a helper reads.
            rows = [x for x in image.view["imports"] if x[1] == (i == 13)]
            ranges += [(image.at(start) + step * r + a, image.at(start) + step * r + b)
                       for r in range(len(rows)) for a, b in parts]
    return {p for a, b in ranges for p in range(a, b)}


def flips(image):
    """Change each byte of the headers and tables in turn."""
    spans = [(0, image.sections + 40 * len(image.view["regions"]))]
    for i in (0, 1, 5, 13):
        start, size = image.view["directories"][i]
        if size:
            spans.append((image.at(start), image.at(start) + size))
    skip = ignored(image)
    return [p for p in sorted({p for a, b in spans for p in range(a, b)}) if p not in skip]


def main():
    problems = []
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        images = {}
        for (who, directory), machine in itertools.product(LINKERS.items(), MACHINES):
            for path in build(work, who, directory, machine):
                images[path] = None
        for compiler, name in (("x86_64-w64-mingw32-gcc", "libgcc_s_seh-1.dll"), ("i686-w64-mingw32-gcc", "libgcc_s_dw2-1.dll")):
            path = Path(run(compiler, f"-print-file-name={name}").strip())
            assert path.is_file(), f"{compiler} has no {name}"
            images[path] = None
        for path, view in zip(images, inspect(images), strict=True):
            name = f"{path.parent.name}/{path.name}"
            if "error" in view:
                problems.append(f"{name}: refused: {view['error']}")
                continue
            images[path] = Image(path, view)
            for key, value in expected(path).items():
                if view[key] != value:
                    problems.append(f"{name}: {key}: found {view[key]}, llvm-readobj {value}")
        if problems:
            sys.exit("\n".join(problems))

        # The files must have what the test is about.
        linked = {path: image for path, image in images.items() if work in path.parents}
        for path, image in linked.items():
            found = {(delayed, len(slots)) for _, delayed, slots in image.view["imports"]}
            want = {"one.dll": set(), "plain.exe": {(False, 2), (False, 1)}, "delay.exe": {(False, 2), (True, 1)},
                    "all.exe": {(True, 2), (True, 1)}, "fixed.exe": {(False, 2), (False, 1)}}[path.name]
            assert found == want, (path, found)
            assert bool(image.view["relocations"]) == (path.name != "fixed.exe"), path
            assert (image.view["exportName"] == "one.dll") == (path.name == "one.dll"), path

        count = 0
        for folder in sorted({p.parent for p in linked}):
            cases = damage(images[folder / "one.dll"], images[folder / "delay.exe"])
            paths = []
            for i, (data, _) in enumerate(cases):
                paths.append(folder / f"damaged-{i}")
                paths[-1].write_bytes(data)
            for i, ((_, reason), got) in enumerate(zip(cases, inspect(paths), strict=True)):
                if reason not in got.get("error", ""):
                    problems.append(f"{folder.name}: damage {i}: expected {reason!r}, got {got.get('error', 'no error')!r}")
            count += len(cases)

            for name in ("one.dll", "delay.exe"):
                image = images[folder / name]
                changed = flips(image)
                paths = []
                for p in changed:
                    paths.append(folder / f"flip-{p}")
                    paths[-1].write_bytes(image.put(p, image.data[p] ^ 0x15, 1))
                for p, got in zip(changed, inspect(paths), strict=True):
                    if got == image.view:
                        problems.append(f"{folder.name}: {name}: changing byte {p:#x} goes unnoticed")
                count += len(changed)
        if problems:
            sys.exit("\n".join(problems))
    print(f"accepted {len(images)} files and noticed {count} changes")


if __name__ == "__main__":
    main()
