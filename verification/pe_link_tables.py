"""Replace the tables of real PE files with ones that Lean writes.

LLD and Bald link programs with DLLs. Lean reads every table, which must
agree with llvm-readobj, and writes them all again in a new section. The old
ones are cleared first. LLVM and Lean must find the same contents in the new
file, and the x86 programs must still run under Wine.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
REPLAY = Path(os.environ["LEAN_PATH"]) / "PeLinkTablesReplay"

FIRST_DEF = """LIBRARY first.dll
EXPORTS
  twice @5
  double_it = twice @9
  hidden @12 NONAME
  shared DATA
  where DATA
  ticks = KERNEL32.GetTickCount
"""
FIRST = """
__declspec(dllexport) int shared = 40;
__declspec(dllexport) int *where = &shared;
int twice(int x) { return x + x; }
int hidden(int x) { return x + 1000; }
int ticks(void);
"""
SECOND = """
struct Failure { int code; };
struct Guard { int *n; ~Guard() { ++*n; } };
int cleaned;
extern "C" __declspec(dllexport) int fail(int x) {
    Guard g{&cleaned};
    if (x > 2) throw Failure{x};
    return x;
}
extern "C" __declspec(dllexport) int guarded(int x) {
    try { return fail(x); } catch (Failure &f) { return 100 * f.code + cleaned; }
}
"""
LAZY = """
__declspec(dllexport) int late(int x) { return x * 3; }
__declspec(dllexport) int later(int x) { return x * 5; }
"""
MAIN = """
#include <stdio.h>
#define IN extern "C" __declspec(dllimport)
IN int twice(int); IN int double_it(int); IN int hidden(int); IN unsigned ticks(void);
IN int guarded(int); IN int late(int); IN int later(int);
IN int shared; IN int *where;
int main() {
    int local = 0;
    try { throw 7; } catch (int n) { local = n; }
    printf("%d %d %d %d %d\\n", twice(3), double_it(4), hidden(5), shared, where == &shared);
    printf("%d %d %d %d %d %d\\n", guarded(1), guarded(6), late(2), later(2), local, ticks() != 0);
    return 3;
}
"""
EXPECTED = "6 8 1005 40 1\n1 602 6 10 7 1\n"
# Without a C library, for a machine that this one cannot run.
BARE = """
__declspec(dllimport) int twice(int); __declspec(dllimport) int hidden(int);
int table[600];
int *pointers[] = {table, table + 5};
int big(int x) { volatile int a[600]; a[x] = twice(x); return a[x] + hidden(x); }
int start(void) { return big(3) + *pointers[1]; }
/* A row that holds the unwind codes itself: three instructions, 16 bytes of stack. */
__asm__(".text\\n.p2align 2\\nplain: sub sp, sp, #16\\nadd sp, sp, #16\\nret\\n"
        ".section .pdata,\\"dr\\"\\n.long plain@IMGREL\\n.long 1 + (3 << 2) + (1 << 23)\\n.text\\n");
"""


def run(*args, **options):
    result = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, **options)
    if result.returncode:
        raise SystemExit(f"failed: {args}\n{result.stdout[-2000:]}{result.stderr[-4000:]}")
    return result.stdout


class Image:
    """A PE file and its bytes as they are in memory."""

    def __init__(self, path):
        self.file = bytearray(path.read_bytes())
        u = lambda f, p: struct.unpack_from("<" + f, self.file, p)[0]
        self.pe = u("I", 60)
        machine = u("H", self.pe + 4)
        self.machine = {0x14C: "i386", 0x8664: "x64", 0xAA64: "arm64"}[machine]
        self.count = u("H", self.pe + 6)
        self.optional = self.pe + 24
        wide = self.machine != "i386"
        self.width = 8 if wide else 4
        self.base = u("Q", self.optional + 24) if wide else u("I", self.optional + 28)
        self.align, self.file_align = u("I", self.optional + 32), u("I", self.optional + 36)
        self.size, self.headers = u("I", self.optional + 56), u("I", self.optional + 60)
        self.directories = self.optional + (112 if wide else 96)
        self.table = self.optional + u("H", self.pe + 20)
        self.sections = [struct.unpack_from("<IIII", self.file, self.table + 40 * i + 8)
                         for i in range(self.count)]

    def directory(self, i):
        return struct.unpack_from("<II", self.file, self.directories + 8 * i)

    def flat(self):
        out = bytearray(self.size)
        out[:self.headers] = self.file[:self.headers]
        for size, address, stored, offset in self.sections:
            n = min(size, stored)
            out[address:address + n] = self.file[offset:offset + n]
        return bytes(out)

    def put(self, address, data):
        for size, start, stored, offset in self.sections:
            if start <= address and address + len(data) <= start + stored:
                self.file[offset + address - start:offset + address - start + len(data)] = data
                return
        raise SystemExit(f"address {address:#x} is not in the file")

    def add_section(self, size):
        """Space for `size` bytes after the image."""
        header = self.table + 40 * self.count
        assert header + 40 <= self.headers and not any(self.file[header:header + 40])
        up = lambda n, a: (n + a - 1) // a * a
        self.file += bytes(up(len(self.file), self.file_align) - len(self.file))
        row = (size, self.size, up(size, self.file_align), len(self.file))
        struct.pack_into("<8sIIIIIIHHI", self.file, header, b".lean", *row, 0, 0, 0, 0, 0xC0000040)
        self.file += bytes(row[2])
        self.sections.append(row)
        self.count += 1
        self.size = up(self.size + size, self.align)
        struct.pack_into("<H", self.file, self.pe + 6, self.count)
        struct.pack_into("<I", self.file, self.optional + 56, self.size)


def lean(path, image, address, thunks):
    memory = path.with_suffix(".memory")
    memory.write_bytes(image.flat())
    directories = [n for i in (0, 1, 3, 5, 13) for n in image.directory(i)]
    return run(REPLAY, memory, image.machine, image.base, address, *directories, *thunks).splitlines()


def tables(lines):
    """What Lean found, in the form that `llvm` gives."""
    found = {k: [] for k in ("import", "delay", "unwind", "relocation", "export")}
    slots = None
    for line in lines:
        kind, *rest = line.split(" ")
        if kind == "import":
            slots = found["delay" if rest[1] == "true" else "import"]
            library = rest[0]
        elif kind == "slot":
            slots.append((library, int(rest[0]), " ".join(rest[1:])))
        elif kind == "unwind":
            found[kind].append((int(rest[0]), int(rest[1])))
        elif kind == "relocation":
            found[kind].append((int(rest[0]), int(rest[1])))
        elif kind == "export":
            target = rest[1] if rest[1].startswith("=") else int(rest[1])
            found[kind] += [(int(rest[0]), name, target) for name in rest[2:] or [""]]
    return {k: sorted(v) for k, v in found.items()}


def llvm(path, image):
    text = run("llvm-readobj", "--coff-imports", "--coff-exports", "--coff-basereloc", "--unwind", path)
    found = {k: [] for k in ("import", "delay", "unwind", "relocation", "export")}
    blocks = lambda name: re.findall(rf"^{name} [{{\[]\n(.*?)^[}}\]]", text, re.MULTILINE | re.DOTALL)
    for kind, name, table in (("import", "Import", "ImportAddressTableRVA"),
                              ("delay", "DelayImport", "ImportAddressTable")):
        for block in blocks(name):
            library = re.search(r"Name: (.*)", block)[1]
            first = int(re.search(rf"{table}: (\w+)", block)[1], 16)
            for i, (symbol, number) in enumerate(re.findall(r"Symbol: (\S*) ?\((\d+)\)", block)):
                spelled = f"{symbol} {number}" if symbol else f"#{number}"
                found[kind].append((library, first + i * image.width, spelled))
    for block in blocks("Export"):
        ordinal, name = re.search(r"Ordinal: (\d+)\n\s*Name: ?(.*)", block).groups()
        forward = re.search(r"ForwardedTo: (.*)", block)
        target = "=" + forward[1] if forward else int(re.search(r"RVA: (\w+)", block)[1], 16)
        if target:
            found["export"].append((int(ordinal), name, target))
    types = {"HIGHLOW": 3, "DIR64": 10}
    for block in blocks("BaseReloc"):
        found["relocation"] += [(int(a, 16), types[t]) for t, a in
                                re.findall(r"Type: (\w+)\n\s*Address: (\w+)", block) if t != "ABSOLUTE"]
    if image.machine == "x64":
        address = r"Address: .*?\(?0x(\w+)\)?\n"
        found["unwind"] = [(int(a, 16) - image.base, int(b, 16) - image.base) for a, b in
                           re.findall(rf"Start{address}\s*End{address}", text)]
    elif image.machine == "arm64":
        for block in re.findall(r"RuntimeFunction \{\n(.*?)^  \}", text, re.MULTILINE | re.DOTALL):
            start = int(re.search(r"Function: .*?\(?0x(\w+)\)?\n", block)[1], 16) - image.base
            length = int(re.search(r"FunctionLength: (\d+)", block)[1])
            found["unwind"].append((start, start + length))
    return {k: sorted(v) for k, v in found.items()}


def compare(what, left, right):
    for kind in left:
        if left[kind] != right[kind]:
            only = lambda a, b: [x for x in a if x not in b][:5]
            raise SystemExit(f"{what}: {kind} differs: {only(left[kind], right[kind])} "
                             f"and {only(right[kind], left[kind])}")


def find_thunks(image, slots):
    """Thunks in executable sections, by the slot they use."""
    memory, found = image.flat(), []
    for i in range(image.count):
        flags = struct.unpack_from("<I", image.file, image.table + 40 * i + 36)[0]
        size, start, stored, _ = image.sections[i]
        if not flags & 0x20000000:
            continue
        for a in range(start, start + min(size, stored) - 11):
            if image.machine == "arm64":
                if a % 4 == 0:
                    page, load, jump = struct.unpack_from("<III", memory, a)
                    if page & 0x9F00001F == 0x90000010 and load & 0xFFC003FF == 0xF9400210 and jump == 0xD61F0200:
                        found.append(a)
            elif memory[a:a + 2] == b"\xff\x25":
                value = struct.unpack_from("<I", memory, a + 2)[0]
                slot = value - image.base if image.machine == "i386" else (a + 6 + value) % 2**32
                if slot in slots:
                    found.append(a)
    return found


def move_delay_rows(image, new):
    """Give the linker's delay stubs the new rows, which they pass to the helper."""
    memory, old = image.flat(), image.directory(13)[0]
    for i in range(image.count):
        flags = struct.unpack_from("<I", image.file, image.table + 40 * i + 36)[0]
        size, start, stored, _ = image.sections[i]
        if not flags & 0x20000000:
            continue
        code = memory[start:start + min(size, stored)]
        # leaq row(%rip), %rcx or pushl $row
        opcode = b"\x68" if image.machine == "i386" else b"\x48\x8d\x0d"
        for match in re.finditer(re.escape(opcode) + b"(?=(....))", code, re.DOTALL):
            field = start + match.end()
            origin = -image.base if image.machine == "i386" else field + 4
            row = (struct.unpack("<I", match[1])[0] + origin) % 2**32
            if row == old:
                image.put(field, struct.pack("<I", (new - origin) % 2**32))
                return
    raise SystemExit("no delay stub uses the first row")


def clear(image, lines, thunks):
    """Remove the old tables, so that nothing can use them."""
    memory = image.flat()
    word = lambda a: struct.unpack_from("<I", memory, a)[0]
    for i, stride, lookup in ((1, 20, 0), (13, 32, 16)):
        row = image.directory(i)[0]
        while row and any(memory[row:row + stride]):
            table = word(row + lookup)
            while any(memory[table:table + image.width]):
                image.put(table, bytes(image.width))
                table += image.width
            image.put(row, bytes(stride))
            row += stride
    for i in (0, 3, 5):
        address, size = image.directory(i)
        if size:
            image.put(address, b"\xee" * size)
    for line in lines:
        if line.startswith("slot "):
            image.put(int(line.split(" ")[1]), b"\xee" * image.width)
    for a in thunks:
        image.put(a, b"\xcc" * (12 if image.machine == "arm64" else 6))


def rewrite(path, out, need):
    image = Image(path)
    old = lean(path, image, 0, [])
    found = tables(old)
    compare(f"{path}: Lean and LLVM", found, llvm(path, image))
    for kind in need:
        if not found[kind]:
            raise SystemExit(f"{path} has no {kind} to test")
    thunks = find_thunks(image, {slot for _, slot, _ in found["import"]})
    if image.machine != "i386" and "import" in need and not thunks:
        raise SystemExit(f"{path} has no thunk to test")
    lines = lean(path, image, image.size, thunks)
    old = [l for l in lines if not l.startswith(("piece ", "directory "))]
    pieces = [(int(a), bytes.fromhex(b)) for k, a, b in
              (l.split(" ") for l in lines if l.startswith("piece "))]
    directories = [tuple(map(int, l.split(" ")[1:])) for l in lines if l.startswith("directory ")]
    if found["delay"]:
        move_delay_rows(image, directories[4][0])
    clear(image, old, thunks)
    start = image.size
    image.add_section(max(a + len(b) for a, b in pieces) - start)
    for address, data in pieces:
        image.put(address, data)
    for i, directory in zip((0, 1, 3, 5, 13), directories):
        struct.pack_into("<II", image.file, image.directories + 8 * i, *directory)
    out.write_bytes(image.file)
    if lean(out, image, 0, thunks) != old:
        raise SystemExit(f"{out}: Lean reads something else than it wrote")
    # LLVM looks for unwind rows in a section named .pdata, where they no
    # longer are. The linker's own bytes are the only possible encoding.
    before, after = Image(path), Image(out)
    rows = [i.flat()[a:a + n] for i in (before, after) for a, n in [i.directory(3)]]
    if rows[0] != rows[1]:
        raise SystemExit(f"{out}: unwind rows differ from the linker's")
    compare(f"{out}: LLVM before and after", {**found, "unwind": []}, {**llvm(out, image), "unwind": []})
    if image.machine == "arm64" and "unwind" in need:
        packed = {l.split(" ")[4] for l in old if l.startswith("unwind ")}
        if packed != {"true", "false"}:
            raise SystemExit(f"{path} needs unwind rows with and without a record")
    return len(old)


def hosted(work, target, linker):
    """A C++ program whose DLLs all want the same address."""
    names = {"first.def": FIRST_DEF, "first.c": FIRST, "second.cpp": SECOND, "lazy.c": LAZY, "main.cpp": MAIN}
    for file, text in names.items():
        (work / file).write_text(text)
    cc = ["clang", f"--target={target}", f"--ld-path={linker}", "-O1", "-w", "-s"]
    dll = [*cc, "-shared", "-Wl,--image-base,0x10000000"]
    run(*dll, "first.c", "first.def", "-o", "first.dll", "-Wl,--out-implib,libfirst.a", cwd=work)
    run(*dll, "second.cpp", "-static", "-lstdc++", "-o", "second.dll", "-Wl,--out-implib,libsecond.a", cwd=work)
    run(*dll, "lazy.c", "-o", "lazy.dll", "-Wl,--out-implib,liblazy.a", cwd=work)
    run(*cc, "main.cpp", "-static", "-L.", "-lfirst", "-lsecond", "-llazy", "-lstdc++", "-ldelayimp",
        "-Wl,-delayload,lazy.dll", "-o", "main.exe", cwd=work)
    new = work / "new"
    new.mkdir()
    unwind = [] if target.startswith("i686") else ["unwind"]
    rows = rewrite(work / "first.dll", new / "first.dll", ["export", "import", "relocation", *unwind])
    rows += rewrite(work / "second.dll", new / "second.dll", ["export", "import", "relocation", *unwind])
    rows += rewrite(work / "lazy.dll", new / "lazy.dll", ["export", "import", "relocation", *unwind])
    rows += rewrite(work / "main.exe", new / "main.exe", ["import", "delay", "relocation", *unwind])
    for directory in (work, new):
        result = subprocess.run(["wine", "main.exe"], cwd=directory, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=100, env={**os.environ, "WINEDEBUG": "-all"})
        if (result.returncode, result.stdout.replace("\r", "")) != (3, EXPECTED):
            raise SystemExit(f"{directory}/main.exe: {result.returncode} {result.stdout!r} {result.stderr[-2000:]}")
    return rows


def bare(work, target, linker):
    (work / "first.c").write_text(FIRST + "int entry(void) { return 1; }\n")
    (work / "first.def").write_text(FIRST_DEF)
    (work / "bare.c").write_text(BARE)
    for name in ("first", "bare"):
        run("clang", f"--target={target}", "-O1", "-c", f"{name}.c", cwd=work)
    run("llvm-dlltool", "-m", "arm64", "-d", "first.def", "-l", "libfirst.a", cwd=work)
    link = [linker, "-m", "arm64pe"]
    run(*link, "-shared", "-e", "entry", "first.o", "first.def", "-o", "first.dll", cwd=work)
    run(*link, "-e", "start", "bare.o", "libfirst.a", "-o", "bare.exe", cwd=work)
    new = work / "new"
    new.mkdir()
    return rewrite(work / "first.dll", new / "first.dll", ["export", "relocation"]) \
        + rewrite(work / "bare.exe", new / "bare.exe", ["import", "relocation", "unwind"])


def main():
    for tool in ("clang", "llvm-readobj", "llvm-dlltool", "wine", "x86_64-w64-mingw32-gcc", "i686-w64-mingw32-gcc"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} is not installed")
    # Set up Wine's own files before two programs need them at once.
    run("wine", "cmd", "/c", "exit", env={**os.environ, "WINEDEBUG": "-all"})
    # As `ld.lld`, Bald writes short import records like LLD. GNU ld writes
    # objects, whose imports cannot be delayed.
    linkers = {name: Path(os.environ[f"{name.upper()}_DIR"]) / "ld.lld" for name in ("LLD", "Bald")}
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(3) as pool:
        jobs = {}
        for machine, build in (("x86_64", hosted), ("i686", hosted), ("aarch64", bare)):
            for name, linker in linkers.items():
                work = Path(directory) / f"{machine}-{name}"
                work.mkdir()
                jobs[machine, name] = pool.submit(build, work, f"{machine}-w64-windows-gnu", linker)
        for (machine, name), job in jobs.items():
            print(f"{machine} linked by {name}: rewrote {job.result()} rows")


if __name__ == "__main__":
    main()
