#!/usr/bin/env python3
"""Check that damaged and outdated PE files do not pass for links of their inputs.

pe_link_programs.py checks the links of its programs with PeLinkMeaningReplay.
This links small ones for each machine with LLD and Bald, and changes them. The
checker must refuse each file that means something else, even if Windows would
run it.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import arm64_windows  # noqa: E402

REPLAY = Path(os.environ["LEAN_PATH"], "PeLinkMeaningReplay")
RUNTIME = Path(os.environ["LEAN_PATH"], "PeLinkRuntimeReplay")
LINKERS = {"lld": Path(os.environ["LLD_DIR"], "lld-link"), "bald": Path(os.environ["BALD_DIR"], "lld-link")}
CLANG = os.environ.get("CLANG", "clang")
# As LLD and Clang name them.
MACHINES = {"x64": "x86_64", "x86": "i686", "arm64": "aarch64"}

LIBRARY = """
unsigned count = 5;
unsigned first(unsigned s, const unsigned char *p, unsigned n) { return s + n * 3 + p[0]; }
unsigned second(unsigned s, const unsigned char *p, unsigned n) { return s * n + 7 + p[0]; }
unsigned (*const chosen)(unsigned, const unsigned char *, unsigned) = second;
"""
REVISION = "unsigned revision(void) { return %d; }"
MAIN = """
__declspec(dllimport) unsigned first(unsigned, const unsigned char *, unsigned);
__declspec(dllimport) unsigned second(unsigned, const unsigned char *, unsigned);
unsigned revision(void);
extern unsigned char msg[];
extern unsigned seed, log;
int one(int), two(int), tail(int), either(int), jumps(int);
typedef void step(void);
extern step *const steps[], *const steps_end[];
unsigned char *volatile pointer = msg + 1;
static int (*const table[])(int) = {one, two, one};
extern unsigned _tls_index;
__declspec(thread) int here = 9;
int start(void) {
  char room[300];
  for (step *const *p = steps; p < steps_end; p++) if (*p) (*p)();
  for (unsigned i = 0; i < sizeof room; i++) ((volatile char *)room)[i] = i;
  unsigned a = %s(seed, pointer, 1) + 3 * second(seed, msg + 1, 5);
  return a + revision() + one(room[7]) * 5 + two(room[8]) + table[log & 1](2) + tail(3) + either(4) + jumps(5) + here++;
}
"""
PARTS = """
extern int absent(int) __attribute__((weak));
unsigned log;
__attribute__((noinline)) int one(int x) { return x + 0x1234; }
__attribute__((noinline)) int two(int x) { return x + 0x4321; }
__attribute__((noinline)) int tail(int x) { return two(x) * 5; }
/* Without dllimport the linker makes a jump through each slot. */
unsigned first(unsigned, const unsigned char *, unsigned), second(unsigned, const unsigned char *, unsigned);
extern unsigned char msg[];
int jumps(int x) { return first(x, msg, 2) - second(x, msg, 3); }
static void early(void) { log = log * 10 + 1; }
static void late(void) { log = log * 10 + 2; }
typedef void step(void);
#pragma section(".CRT$XCA", read)
#pragma section(".CRT$XCU", read)
#pragma section(".CRT$XCZ", read)
__declspec(allocate(".CRT$XCA")) step *const steps[1] = {0};
__declspec(allocate(".CRT$XCU")) step *const run_early = early;
__declspec(allocate(".CRT$XCU")) step *const run_late = late;
__declspec(allocate(".CRT$XCZ")) step *const steps_end[1] = {0};
#ifdef _WIN64
#pragma comment(linker, "/include:run_early /include:run_late")
#else
#pragma comment(linker, "/include:_run_early /include:_run_late")
#endif
"""
DATA = """
unsigned char msg[] = {42, 's', 'm', 'a', 'l', 'l'};
__declspec(selectany) unsigned seed = %d;
"""
OTHER = "__declspec(selectany) unsigned seed = 99;"
TLS = """
#ifndef _WIN64
__asm__(".globl __tls_array\\n__tls_array = 0x2c");
#endif
#pragma section(".tls", read, write)
#pragma section(".tls$ZZZ", read, write)
__declspec(allocate(".tls")) char tls_start[4] = {42};
__declspec(allocate(".tls$ZZZ")) char tls_end = 0;
unsigned _tls_index;
extern unsigned log;
static void attach(void *a, unsigned reason, void *b) { log = reason; }
void (*const callbacks[])(void *, unsigned, void *) = {attach, 0};
const struct { const void *x[4]; unsigned a, b; } _tls_used = {{tls_start, &tls_end, &_tls_index, callbacks}, 0, 0};
"""
# `either` means one of the two functions.
ALIAS = ".weak {0}either\n.set {0}either, {0}{1}\n"
RESOURCE = '7 RCDATA { "seven" }\nnamed RCDATA { "by name" }\n'

ERRORS = []


def run(*args, where, **kwargs):
    result = subprocess.run([str(a) for a in args], cwd=where, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=100, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(str(a) for a in args)}\n{result.stdout}")
    return result.stdout


def expect(work, name, passes, output, args, called="lld-link"):
    """Check a file, and note it if the checker disagrees."""
    result = subprocess.run([REPLAY, output, called, *args], cwd=work, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=100)
    if result.returncode not in (0, 1) or (result.returncode == 0) != passes:
        ERRORS.append(f"{work.name}: {'rejected' if passes else 'accepted'} {name}: {result.stdout}")
    # A flipped bit can also give a version that nobody has defined.
    elif result.returncode and "unsupported" in result.stdout and not name.startswith("bit "):
        ERRORS.append(f"{work.name}: did not check {name}: {result.stdout}")
    return result


def outside(work, name, args, reason, called):
    """Require that the claim is not about a link, for a reason with this text."""
    result = subprocess.run([REPLAY, "app.exe", called, *args], cwd=work, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=100)
    if result.returncode or not result.stdout.startswith("outside: ") or reason not in result.stdout:
        ERRORS.append(f"{work.name}: {name} is not outside the claim: {result.stdout}")


class Project:
    """A DLL and a program that uses it, in a directory of their own."""

    def __init__(self, work, machine, linker, incremental=False, debug=()):
        self.work, self.machine, self.linker, self.debug = work, machine, linker, debug
        self.clang = MACHINES[machine]
        self.env = {**os.environ, "BALD_CACHE": "0", "BALD_INTERNAL_REPLACE_SPACING": "0"}
        self.env.pop("BALD_INCREMENTAL", None)
        if incremental:
            del self.env["BALD_CACHE"]
        self.incremental, self.patches = incremental, 0
        work.mkdir()
        # Links that drop unused sections are seldom patched.
        common = [f"/machine:{machine}", "/nodefaultlib", "/opt:noref,noicf" if incremental else "/opt:ref,noicf", "/safeseh:no",
                  *(["/incremental"] if incremental else [])]
        self.dll = [*common, "/dll", "/noentry", "/out:checks.dll", "/implib:checks.lib", "/export:first", "/export:second",
                    "/export:count,DATA", "/export:chosen,DATA", "library.obj"]
        self.exe = [*common, "/entry:start", "/subsystem:console", "/out:app.exe", "main.obj", "parts.obj", "data.obj",
                    "other.obj", "tls.obj", "resource.obj", "alias.obj", "revision.lib", "checks.lib", *debug]
        for name, source in {"library": LIBRARY, "parts": PARTS, "other": OTHER, "tls": TLS}.items():
            self.compile(name, source)
        (work / "resource.rc").write_text(RESOURCE)
        run(f"{self.clang}-w64-mingw32-windres", "resource.rc", "resource.obj", where=work)
        self.edit(19, 7, "first", "one")

    def compile(self, name, source):
        (self.work / f"{name}.c").write_text(source)
        run(CLANG, f"--target={self.clang}-pc-windows-msvc", "-O1", "-ffreestanding", "-fno-builtin", "-funwind-tables",
            "-fno-stack-protector", "-mno-stack-arg-probe", *(["-g", "-gcodeview"] if self.debug else []), "-c", f"{name}.c", "-o", f"{name}.obj", where=self.work)

    def edit(self, seed, revision, called, either):
        self.compile("data", DATA % seed)
        self.compile("main", MAIN % called)
        self.compile("revision", REVISION % revision)
        self.compile("unused", f"int gone(void); int unused(void) {{ return gone() + {seed}; }}")
        (self.work / "alias.s").write_text(ALIAS.format("_" if self.machine == "x86" else "", either))
        run(CLANG, f"--target={self.clang}-pc-windows-msvc", "-c", "alias.s", "-o", "alias.obj", where=self.work)
        (self.work / "revision.lib").unlink(missing_ok=True)
        run("llvm-ar", "rcs", "revision.lib", "unused.obj", "revision.obj", where=self.work)

    def link(self):
        for args in self.dll, self.exe:
            report = ["--stats", "--no-fork"] if self.incremental else []
            self.patches += "patch-link:" in run(self.linker, *report, *args, where=self.work, env=self.env)
        expect(self.work, "its DLL", True, "checks.dll", self.dll)
        expect(self.work, "its program", True, "app.exe", self.exe)


class Image:
    """Finds the places to change, without the checker or a linker."""

    def __init__(self, path):
        self.raw = path.read_bytes()
        self.header = self.number(60)
        self.optional = self.header + 24
        self.wide = self.number(self.optional, 2) == 0x20B
        self.word = 8 if self.wide else 4
        self.tables = self.optional + (112 if self.wide else 96)
        self.sections = {}
        for i in range(self.number(self.header + 6, 2)):
            at = self.tables + 128 + 40 * i
            name, size, rva, stored, offset = struct.unpack_from("<8s4I", self.raw, at)
            self.sections[name.rstrip(b"\0").decode()] = (rva, offset, min(size, stored), at)

    def number(self, at, size=4):
        return int.from_bytes(self.raw[at:at + size], "little")

    def offset(self, rva):
        for start, offset, size, _ in self.sections.values():
            if start <= rva < start + size:
                return offset + rva - start
        raise ValueError(rva)

    def directory(self, i):
        return self.number(self.tables + 8 * i)

    def set(self, *changes):
        raw = bytearray(self.raw)
        for at, new in changes:
            new = new.to_bytes(4, "little") if isinstance(new, int) else new
            raw[at:at + len(new)] = new
        assert raw != self.raw
        return bytes(raw)

    def swap(self, *places, size):
        """Exchange pairs of fields."""
        return self.set(*((x, self.raw[y:y + size]) for a, b in places for x, y in ((a, b), (b, a))))

    def add(self, at, value):
        return self.set((at, (self.number(at) + value) % 2**32))


def damaged_library(image):
    exports = image.offset(image.directory(0))
    addresses, names, ordinals = (image.offset(image.number(exports + n)) for n in (28, 32, 36))
    yield "an export of the wrong function", image.swap((addresses, addresses + 4), size=4)
    yield "exchanged export ordinals", image.swap((ordinals, ordinals + 2), size=2)
    yield "another name of the DLL", image.set((image.offset(image.number(exports + 12)), b"X"))
    yield "another name of an export", image.set((image.offset(image.number(names)), b"X"))


def damaged_program(image, project):
    word, raw = image.word, image.raw
    text, start, size, _ = image.sections[".text"]
    find = lambda pattern: next(i for i in range(start, start + size) if raw.startswith(pattern, i))
    code = lambda n: n - start + text
    descriptor = image.offset(image.directory(1))
    slots = image.offset(image.number(descriptor + 16))
    lookup = image.offset(image.number(descriptor))
    if project.machine != "arm64":
        # Calls of x86 have the distance after the opcode.
        one, two = (find(b) for b in ((b"\x34\x12\x00\x00", b"\x21\x43\x00\x00")))
        starts = [p // 16 * 16 for p in (one, two)]
        calls = [i + 1 for i in range(start, start + size - 5) if raw[i] == 0xE8
                 and (i + 5 + image.number(i + 1)) % 2**32 in range(start, start + size)]
        target = lambda at: (at + 4 + image.number(at)) % 2**32
        first = next(at for at in calls if target(at) == starts[0])
        yield "a call of the wrong function", image.add(first, starts[1] - starts[0])
        other = next(at for at in calls if target(at) == starts[1])
        yield "two exchanged calls", image.set((first, starts[1] - first - 4), (other, (starts[0] - other - 4) % 2**32))
        jump, last = (i + 2 for i in range(start, start + size - 5) if raw[i:i + 2] == b"\xff\x25")
        distance = last - jump if word == 8 else 0
        slot, other = image.number(jump), image.number(last)
        yield "two exchanged import jumps", image.set((jump, other + distance), (last, slot - distance))
    if project.machine == "x64":
        iat = image.number(descriptor + 16)
        for i in range(start, start + size - 6):
            if raw[i:i + 2] == b"\xff\x15" and code(i) + 6 + image.number(i + 2) == iat:
                yield "a call through the wrong import slot", image.add(i + 2, 8)
                break
    rows = [("two constructors in the wrong order", ".CRT", lambda p: image.swap((p + word, p + 2 * word), size=word)),
            ("a constructor before the list", ".CRT", lambda p: image.set((p, raw[p + word:p + 2 * word]))),
            ("a constructor after the list", ".CRT", lambda p: image.set((p + 3 * word, raw[p + word:p + 2 * word]))),
            ("a constructor that runs twice", ".CRT", lambda p: image.set((p + 2 * word, raw[p + word:p + 2 * word])))]
    if ".CRT" in image.sections:
        for name, section, change in rows:
            rva, offset, stored, _ = image.sections[section]
            list_ = next(p for p in range(offset, offset + stored, word)
                         if not image.number(p, word) and image.number(p + word, word) and image.number(p + 2 * word, word))
            yield name, change(list_)
    yield "another entry point", image.add(image.optional + 16, 4)
    yield "writable code", image.set((image.sections[".text"][3] + 39, b"\xe0"))
    data = image.offset(image.directory(9))
    yield "a changed byte of code", image.set((start, bytes([raw[start] ^ 1])))
    message = raw.index(b"*small")
    yield "a changed byte of data", image.set((message + 2, b"M"))
    yield "exchanged imports", image.swap((slots, slots + word), (lookup, lookup + word), size=word)
    yield "another DLL", image.set((image.offset(image.number(descriptor + 12)), b"X"))
    yield "another import", image.set((image.offset(image.number(lookup)) + 2, b"X"))
    yield "an import table without an end", image.set((descriptor + 20, b"X"))
    if image.directory(3):
        rows = image.offset(image.directory(3))
        yield "another unwind record", image.set((rows + (4 if project.machine == "arm64" else 8), raw[rows + 20:rows + 24])
                                                 if project.machine != "arm64" else (rows + 4, raw[rows + 12:rows + 16]))
        yield "a missing exception row", image.add(image.tables + 8 * 3 + 4, -(8 if project.machine == "arm64" else 12))
    if image.directory(5):
        yield "a base relocation of another field", image.add(image.offset(image.directory(5)) + 8, 2)
    yield "another size of the TLS directory", image.set((image.tables + 8 * 9 + 4, b"\x10"))
    yield "other TLS callbacks", image.add(data + 3 * word, word)
    yield "an empty TLS template", image.set((data + word, raw[data:data + word]))
    resources = image.offset(image.directory(2))
    yield "a changed resource", image.set((raw.index(b"seven", resources), b"S"))
    yield "no resources", image.set((image.tables + 16, bytes(8)))
    yield "no thread-local storage", image.set((image.tables + 72, bytes(8)))


def free(image):
    """Bytes that may change. Windows fills the import slots by the other table."""
    word = image.word
    descriptor = image.offset(image.directory(1))
    slots, name = (image.offset(image.number(descriptor + n)) for n in (16, 12))
    # It ignores case in the names of DLLs. A template can have a greater alignment.
    alignment = image.offset(image.directory(9)) + 4 * word + 6
    return {*range(slots, slots + 2 * word), *range(name, name + len("checks.dll")), alignment}


def flips(image, sections):
    """Any single bit of these sections. Bytes between two parts mean nothing."""
    skipped = free(image)
    for name in sections:
        if name not in image.sections:
            continue
        rva, offset, size, _ = image.sections[name]
        for p in range(offset, offset + size):
            if image.raw[p] in (0, 0xCC) or p in skipped:
                continue
            for bit in (p % 4, 4 + p % 3):
                yield f"bit {bit} of byte {p - offset} of {name}", image.set((p, bytes([image.raw[p] ^ 1 << bit])))


def refuse(project, file, args, cases):
    cases = list(cases)

    def attempt(item):
        i, (name, raw) = item
        path = project.work / f"damaged-{i}-{file}"
        path.write_bytes(raw)
        expect(project.work, name, False, path.name, args)
        path.unlink()

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(attempt, enumerate(cases)))
    return len(cases)


def damages(root, machine, linker):
    project = Project(root / f"{machine}-{linker}", machine, LINKERS[linker])
    project.link()
    work = project.work
    program, library = Image(work / "app.exe"), Image(work / "checks.dll")
    changed = list(damaged_program(program, project))
    count = refuse(project, "app.exe", project.exe, changed) + refuse(project, "checks.dll", project.dll, damaged_library(library))
    # Windows runs a program whose calls go to the wrong function.
    if machine != "arm64":
        (work / "wrong.exe").write_bytes(dict(changed)["a call of the wrong function"])
        run(RUNTIME, "wrong.exe", where=work)
    count += refuse(project, "app.exe", project.exe, flips(program, [".text", ".data", ".rdata", ".CRT", ".tls", ".pdata", ".xdata", ".rsrc"]))

    # The same file, with other inputs.
    def instead(name, change):
        nonlocal count
        args = list(project.exe)
        change(args)
        expect(work, name, False, "app.exe", args)
        count += 1

    def exchange(args):
        i, j = args.index("data.obj"), args.index("other.obj")
        args[i], args[j] = args[j], args[i]

    instead("the other of two equal names", exchange)
    # Both agree on the address, but not on the DLL.
    renamed = (work / "checks.lib").read_bytes().replace(b"checks.dll", b"others.dll")
    (work / "renamed.lib").write_bytes(renamed)
    instead("an import library for another DLL", lambda args: args.__setitem__(args.index("checks.lib"), "renamed.lib"))
    instead("another entry point", lambda args: args.__setitem__(args.index("/entry:start"), "/entry:tail"))
    instead("another subsystem", lambda args: args.__setitem__(args.index("/subsystem:console"), "/subsystem:windows"))
    instead("no safe place to run", lambda args: args.append("/nxcompat:no"))
    instead("an export that is missing", lambda args: args.append("/export:tail"))
    instead("another resource", lambda args: args.remove("resource.obj"))
    return f"{work.name}: {count} changes rejected"


def edits(root, machine, linker, incremental):
    """After each edit the last file is out of date."""
    name = f"{machine}-{linker}{'-relinked' if incremental else ''}-edits"
    project = Project(root / name, machine, LINKERS[linker], incremental)
    project.link()
    stages = [(19, 7, "second", "one"), (19, 7, "second", "two"), (23, 7, "second", "two"), (23, 9, "second", "two"), (19, 7, "first", "one")]
    for stage in stages:
        project.edit(*stage)
        expect(project.work, f"the program from before the edit to {stage}", False, "app.exe", project.exe)
        project.link()
    if incremental and project.patches < 3:
        ERRORS.append(f"{name}: only {project.patches} links were patches")
    return f"{name}: {len(stages)} outdated programs rejected, {project.patches} patches"


def jumps(image, machine):
    """Jumps between functions, as (place, target). Bald surrounds them with traps."""
    text, start, size, _ = image.sections[".text"]
    trap = bytes.fromhex("200020d4") if machine == "arm64" else b"\xcc" * 4
    for at in range(start + 4, start + size - 8, 4 if machine == "arm64" else 1):
        if image.raw[at - 4:at] != trap:
            continue
        if machine == "arm64":
            word = image.number(at)
            if word >> 26 == 5 and image.raw[at + 4:at + 8] == trap:
                yield at, at + 4 * ((word & 0x3FFFFFF) - ((word & 0x2000000) << 1))
        elif image.raw[at] == 0xE9 and image.raw[at + 5:at + 8] == trap[:3]:
            yield at, at + 5 + int.from_bytes(image.raw[at + 1:at + 5], "little", signed=True)


def leave(machine, at, target):
    """A jump at `at`, as a change for Image.set."""
    if machine == "arm64":
        return at, 5 << 26 | ((target - at) // 4 & 0x3FFFFFF)
    return at + 1, (target - at - 5) % 2**32


def moves(root, machine):
    """Functions that outgrow their place leave jumps behind, one for each."""
    project = Project(root / f"{machine}-moved", machine, LINKERS["bald"], True)
    project.link()
    project.compile("parts", PARTS.replace("return x + 0x1234;", "for (int i = 0; i < x; i++) log ^= log * 3 + i; return x + 0x1234;"))
    before = project.patches
    project.link()
    image = Image(project.work / "app.exe")
    found = list(jumps(image, machine))
    if project.patches == before or len(found) < 3:
        ERRORS.append(f"{machine}-moved: {len(found)} jumps in {project.patches - before} patches")
        return "no functions were moved"
    (a, one), (b, two) = found[:2]
    text, start, *_ = image.sections[".text"]
    pointers = {image.number(image.optional + (24 if image.wide else 28), image.word) + p - start + text: p for p, _ in found}
    # The table in main.obj has the addresses of two of them.
    _, offset, size, _ = image.sections[".rdata"]
    held = next(p for p in range(offset, offset + size, image.word) if image.number(p, image.word) in pointers)
    old = pointers[image.number(held, image.word)]
    count = refuse(project, "app.exe", project.exe, [
        ("two exchanged jumps", image.set(leave(machine, a, two), leave(machine, b, one))),
        ("a jump into a function", image.set(leave(machine, a, one + 4))),
        ("a pointer that differs from the others", image.set((held, image.number(held) + dict(found)[old] - old))),
    ])
    return f"{machine}-moved: {len(found)} functions left jumps, {count} changes rejected"


def tables(root):
    """Patches leave a table of a program's own with room in between and libraries in an older order."""
    work = root / "tables"
    work.mkdir()
    entry = '#pragma section(".list", read)\n__declspec(allocate(".list")) const int in_%s = %d;\n'
    sources = {"one": entry % ("one", 1) + "int one(void) { return 1; }", "two": entry % ("two", 2) + "int two(void) { return 2; }",
               "main": entry % ("main", 3) + "int one(void), two(void); const int *volatile list; int start(void) { list = &in_main; return one() + two(); }"}
    for name, source in sources.items():
        (work / f"{name}.c").write_text(source)
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-c", f"{name}.c", "-o", f"{name}.obj", where=work)
    run("llvm-ar", "rcs", "both.lib", "one.obj", "two.obj", where=work)
    args = ["/nodefaultlib", "/opt:noref,noicf", "/entry:start", "/subsystem:console", "/out:app.exe", "main.obj", "both.lib"]
    run(LINKERS["lld"], *args, where=work)
    image = Image(work / "app.exe")
    _, at, _, header = image.sections[".list"]
    words = lambda *values: image.set((header + 8, 4 * len(values)), (at, b"".join(v.to_bytes(4, "little") for v in values)))
    # What is in the table, and whether a full link and an incremental link may leave it.
    expect(work, "the program with a table", True, "app.exe", args)
    cases = [((3, 2, 1), False, True), ((3, 0, 1, 2), False, True), ((3, 0, 2, 0, 0, 1), False, True),
             ((1, 3, 2), False, False), ((3, 7, 1, 2), False, False), ((3, 1), False, False), ((3, 1, 1), False, False)]
    for values, full, patched in cases:
        (work / "table.exe").write_bytes(words(*values))
        expect(work, f"the table {values}", full, "table.exe", args)
        expect(work, f"the table {values} of an incremental link", patched, "table.exe", ["/incremental", *args])
    return f"tables: {len(cases)} tables checked for full and incremental links"


def malformed(root):
    """Objects that no compiler writes, given for a program that was linked from a good one."""
    work = root / "malformed"
    work.mkdir()

    def coff(*fields, row=0):
        """A function of 16 bytes with relocations (offset, type) of its own symbol."""
        size = 10 * len(fields)
        header = struct.pack("<HHIIIHH", 0x8664, 1, 0, 76 + size, 1, 0, 0)
        section = struct.pack("<8s6IHHI", b".text", 0, 0, 16, 60, 76 if fields else 0, 0, len(fields), 0, 0x60500020)
        return b"".join((header, section, b"\x56" + bytes(15), *(struct.pack("<IIH", at, row, kind) for at, kind in fields),
                         struct.pack("<8sIhHBB", b"start", 0, 1, 0x20, 2, 0), struct.pack("<I", 4)))

    args = ["/nodefaultlib", "/entry:start", "/subsystem:console", "/fixed:no", "/out:app.exe", "main.obj"]
    good, count = coff((1, 4)), 0
    # REL32 and REL32_1 to REL32_5 count from different places.
    for kind in range(4, 10):
        (work / "main.obj").write_bytes(coff((1, kind)))
        run(LINKERS["lld"], *args, where=work)
        expect(work, f"relocation type {kind}", True, "app.exe", args)
        image = Image(work / "app.exe")
        start = image.sections[".text"][1]
        for at in 1, 5:
            (work / "bad.exe").write_bytes(image.add(start + at, 1))
            expect(work, f"relocation type {kind} with another byte {at}", False, "bad.exe", args)
            count += 1
    (work / "main.obj").write_bytes(good)
    run(LINKERS["lld"], *args, where=work)
    expect(work, "a small object", True, "app.exe", args)
    cases = {"a field past the end": coff((9, 1)), "fields that overlap": coff((1, 1), (8, 4)), "a repeated field": coff((1, 4), (1, 4)),
             "an unknown relocation": coff((1, 17)), "a missing symbol": coff((1, 4), row=1)}
    # The last four bytes are the size of an empty string table, which nothing needs.
    cases |= {f"the first {n} bytes": good[:n] for n in range(len(good) - 4)}

    def attempt(item):
        i, (name, raw) = item
        (work / f"{i}.obj").write_bytes(raw)
        expect(work, name, False, "app.exe", [*args[:-1], f"{i}.obj"])

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(attempt, enumerate(cases.items())))
    return f"malformed: {count + len(cases)} changes rejected"


def declarations(root):
    """A symbol without a section can declare an empty one. Its value has the flags, which decide where that starts."""
    work = root / "declarations"
    work.mkdir()

    def coff(flags, name=b".data$b"):
        """A byte of `.data$a`, the declared section, and code with the address of that."""
        section = lambda name, *fields: struct.pack("<8s6IHHI", name, 0, 0, *fields)
        symbol = lambda *fields: struct.pack("<8sIhHBB", *fields, 0)
        return b"".join((struct.pack("<HHIIIHH", 0x8664, 2, 0, 119, 2, 0, 0),
                         section(b".text", 8, 100, 108, 0, 1, 0, 0x60500020), section(b".data$a", 1, 118, 0, 0, 0, 0, 0xC0100040),
                         bytes(8), struct.pack("<IIH", 0, 1, 3), b"\xaa",
                         symbol(b"start", 0, 1, 0x20, 2), symbol(name, flags, 0, 0, 104), struct.pack("<I", 8) + b"far\0"))

    args = ["/nodefaultlib", "/entry:start", "/subsystem:console", "/fixed", "/out:app.exe", "main.obj"]
    # Flags by the alignment that they ask for.
    groups = {4: (0, 0xC0000040, 0xC0100040, 0xC1300040), 64: (0xC0400040, 0xC0500040, 0xC1700040), 1024: (0xC0800040, 0xC0B00040),
              1: (0xC0000048, 0xC0700048)}
    good, bad = 0, 0
    for linker in LINKERS:
        for align, group in groups.items():
            for flags in group:
                (work / "main.obj").write_bytes(coff(flags))
                run(LINKERS[linker], *args, where=work)
                expect(work, f"{linker}: a section declared with {flags:#x}", True, "app.exe", args)
                good += 1
            # A place is also good for less.
            for other, (*_, flags) in groups.items():
                if other != align:
                    (work / "main.obj").write_bytes(coff(flags))
                    expect(work, f"{linker}: a section declared with {group[-1]:#x}, not {flags:#x}", other < align, "app.exe", args)
                    good, bad = (good + 1, bad) if other < align else (good, bad + 1)
        # LLD refuses such a name, whether the string table has it or not.
        (work / "main.obj").write_bytes(coff(0, b"/4"))
        expect(work, f"{linker}: a declared section `/4`", False, "app.exe", args)
        bad += 1
    return f"declarations: {good} programs accepted, {bad} rejected"


def directives(root):
    """An object can have several `.drectve` sections. LLD obeys only the last and GNU ld only the first."""
    work = root / "directives"
    work.mkdir()

    def coff(*parts, declare=False):
        """The functions `start`, `f` and `g`, and a section with each of these texts. With `declare`, a symbol declares another."""
        sections = [(b".text", 0x60500020, b"\xc3" * 3), *((b".drectve", 0x100A00, p.encode()) for p in parts)]
        at = 20 + 40 * len(sections)
        headers, body = b"", b""
        for name, flags, data in sections:
            headers += struct.pack("<8s6IHHI", name, 0, 0, len(data), at + len(body), 0, 0, 0, 0, flags)
            body += data
        symbols = b"".join(struct.pack("<8sIhHBB", name, i, 1, 0x20, 2, 0) for i, name in enumerate((b"start", b"f", b"g")))
        if declare:
            symbols += struct.pack("<8sIhHBB", b".drectve", 0x100A00, 0, 0, 104, 0)
        return struct.pack("<HHIIIHH", 0x8664, len(sections), 0, at + len(body), 3 + declare, 0, 0) + headers + body + symbols + struct.pack("<I", 4)

    gnu = ["-m", "i386pep", "--shared", "-e", "start", "-o", "app.dll", "main.o"]
    lld = ["/dll", "/noentry", "/out:app.dll", "main.o"]
    calls = [(called, path.with_name(called), args) for path in LINKERS.values() for called, args in (("lld-link", lld), ("ld.lld", gnu))]
    (work / "ld").symlink_to(LINKERS["bald"].resolve())
    calls += [("ld", path, gnu) for path in (work / "ld", shutil.which("x86_64-w64-mingw32-ld")) if path]
    count = 0
    for called, path, args in calls:
        # Each spelling is one that the linker reads. LLD skips an empty word.
        f, g = (f" {'"" /' if called == 'lld-link' else '-'}export:{name} " for name in "fg")
        obeyed, ignored = (f, g) if called == "ld" else (g, f)
        (work / "main.o").write_bytes(coff(f, g))
        run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
        expect(work, f"two texts by {path}", True, "app.dll", args, called)
        for parts, passes in (((obeyed,), True), ((ignored,), False), ((f + g,), False), ((g, f), False)):
            (work / "main.o").write_bytes(coff(*parts))
            expect(work, f"two texts by {path} as {parts}", passes, "app.dll", args, called)
            count += not passes
    # A section that only a symbol declares has no text, and hides none.
    for called, path, args in calls:
        if called != "ld":
            export = f" {'/' if called == 'lld-link' else '-'}export:f "
            (work / "main.o").write_bytes(coff(export, declare=True))
            run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            expect(work, f"a declared section by {path}", True, "app.dll", args, called)
    # A word that is no option, a number after NONAME, and one that is not octal. LLD refuses them.
    for text, reason in ("xexport:f", "unsupported directive"), ("/export:f,noname,@1", "after NONAME"), ("/export:f,@08", "invalid number"):
        (work / "main.o").write_bytes(coff(f" {text} "))
        if subprocess.run([LINKERS["lld"], *lld], cwd=work, capture_output=True).returncode != 1:
            ERRORS.append(f"LLD reads {text}")
        result = subprocess.run([REPLAY, "app.dll", "lld-link", *lld], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 1 or reason not in result.stdout:
            ERRORS.append(f"the Lean linker reads {text}: {result.stdout}")
    # GNU ld warns of these and goes on, or reads the size as 0.
    for text in "-stack:0x20000", "/stack:0x20000", "-heap 5", "/include:f", "/export:f", "-EXPORT:f", "-merge:.a=.b":
        (work / "main.o").write_bytes(coff(f" {text} "))
        for called, path, args in calls:
            if called == "ld":
                run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
        result = subprocess.run([REPLAY, "app.dll", "ld", *gnu], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode != 1 or "unsupported directive" not in result.stdout:
            ERRORS.append(f"the Lean linker reads {text} for GNU ld: {result.stdout}")
    # Ordinals are written as in C in `/export`, and in definition files for GNU ld but not for LLD.
    accepted = len(calls)
    for called, path, args in calls:
        if called == "lld-link":
            write = lambda n: (work / "main.o").write_bytes(coff(f" /export:f,@{n} "))
        else:
            (work / "main.o").write_bytes(coff())
            write = lambda n: (work / "main.def").write_text(f"EXPORTS\nf @{n}\n")
            args = [*args, "main.def"]
        write("010")
        run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
        same, other = ("10", "8") if called == "ld.lld" else ("8", "10")
        for number, passes in ("010", True), (same, True), (other, False):
            write(number)
            expect(work, f"ordinal 010 by {path} as {number}", passes, "app.dll", args, called)
            accepted, count = accepted + passes, count + (not passes)
    # A target with a dot is in another DLL, wherever the dot is. Bald refuses one in front of a name without another.
    for called, path, args in calls:
        if called == "lld-link":
            (work / "main.o").write_bytes(coff(" /export:f=.a.b "))
            run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            expect(work, f"a forwarder by {path}", True, "app.dll", args, called)
            (work / "main.o").write_bytes(coff(" /export:f "))
            expect(work, f"a forwarder by {path} as an export", False, "app.dll", args, called)
            accepted, count = accepted + 1, count + 1
    more, less = names(work)
    return f"directives: {accepted + more} links accepted, {count + less} rejected for other objects"


def names(work):
    """What `/merge`, `/alternatename` and `/aligncomm` of an object say, also of names that are not ASCII."""
    (work / "lean").mkdir()
    lean = work / "lean/lld-link"
    lean.symlink_to(REPLAY.with_name("PeLinkMain").resolve())
    args = ["/entry:start", "/subsystem:console", "/nodefaultlib", "/opt:noref", "/out:names.exe", "main.obj"]

    def write(directives):
        (work / "main.s").write_text(f"""
.globl start
start:
  leaq f(%rip), %rax
  leaq big(%rip), %rcx
  ret
.globl "é"
"é": ret
.globl g
g: nop
  ret
.data
  .byte 1
.section ".xé","dr"
  .quad 1
.section .y,"dr"
  .quad 2
.comm big, 64
.section .drectve,"yni"
  .ascii "{directives}"
""")
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-c", "main.s", "-o", "main.obj", where=work)

    good = bad = 0
    target, wide = "/alternatename:f=é ", "/aligncomm:big,0x9 "
    # The order of the rules does not matter, and the first for a name counts.
    merged = {"/merge:.xé=.y /merge:.y=.z /merge:.y=.w ": {".z"}, "/merge:.y=.z /merge:.xé=.y ": {".z"}, "/merge:.xé=.y ": {".y"}}
    for linker, path in {**LINKERS, "lean": lean}.items():
        for rules, kept in {"": {".xé", ".y"}, **merged}.items():
            write(target + wide + rules)
            run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            left = {".xé", ".y", ".z", ".w"} & set(Image(work / "names.exe").sections)
            if left != kept:
                ERRORS.append(f"{linker} has {left} after {rules}, not {kept}")
            expect(work, f"{linker} with {rules}", True, "names.exe", args)
            good += 1
        # In a file of the Lean linker `big` starts a section, so that it has every alignment.
        for text in ["/alternatename:f=g " + wide, target + "/aligncomm:big,12 "][:1 if linker == "lean" else 2]:
            write(text)
            expect(work, f"a program by {linker} for {text}", False, "names.exe", args)
            bad += 1
    return good, bad


def definitions(root):
    """Definition files as LLD reads them. Each comes with one that says something else."""
    work = root / "definitions"
    work.mkdir()
    (work / "main.s").write_text("""
.irp name, start, f, g, data, "x.y", "a'b"
.globl "\\name"
"\\name": nop
  ret
.endr
""")
    run(CLANG, "--target=x86_64-pc-windows-msvc", "-c", "main.s", "-o", "main.obj", where=work)
    args = ["/dll", "/noentry", "/nodefaultlib", "/opt:noref", "/def:main.def", "/out:app.dll", "main.obj"]
    good = bad = 0
    pairs = {
        # An attribute is in capitals, so this is the next export.
        "EXPORTS\nf data": "EXPORTS\nf DATA",
        "EXPORTS\nf @3 DATA ; data\ng": "EXPORTS\nf @4 DATA\ng",
        # Quotation marks take away the meaning of a keyword, but not of `@`.
        'EXPORTS f "@5"\n"data"': "EXPORTS f @6 data",
        "EXPORTS f @ 7 NONAME g": "EXPORTS f @7 g",
        # Zero is none, and the last number counts.
        "EXPORTS f @0 g": "EXPORTS f @2 g",
        "EXPORTS f @3 @4": "EXPORTS f @3",
        "EXPORTS a'b=g f=start": "EXPORTS a'b=f f=start",
        "EXPORTS x=k.y\nx.y=x.y": "EXPORTS x=k.z\nx.y=x.y",
        "EXPORTS x.y=x.y": "EXPORTS x.y=k.y",
        "EXPORTS f\nHEAPSIZE 0X4000,0x2000\nHEAPSIZE 040000": "EXPORTS f\nHEAPSIZE 0x4000,0x3000",
        # The claim leaves out the version of an image.
        "EXPORTS f\nVERSION 3.": "EXPORTS g\nVERSION 3.",
        "LIBRARY app BASE=0x10000000 EXPORTS f": "LIBRARY app BASE=0x20000000 EXPORTS f",
    }
    for linker, path in LINKERS.items():
        for text, other in pairs.items():
            (work / "main.def").write_text(text)
            run(path, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            expect(work, f"{text!r} by {linker}", True, "app.dll", args)
            (work / "main.def").write_text(other)
            expect(work, f"{text!r} by {linker} for {other!r}", False, "app.dll", args)
            good, bad = good + 1, bad + 1
    # LLD refuses these too, or names the DLL and its import library differently.
    for text in "EXPORTS f NONAME", "EXPORTS f,g", "VERSION x", 'EXPORTS "f', "LIBRARY BASE=1", "f", "LIBRARY a\nLIBRARY b":
        (work / "main.def").write_text(text)
        if subprocess.run([REPLAY, "app.dll", "lld-link", *args], cwd=work, capture_output=True).returncode != 1:
            ERRORS.append(f"the Lean linker reads {text!r}")
    return f"definitions: {good} links accepted, {bad} rejected for other files"


def folds(root):
    """Functions with equal bytes may share an address only if their relocations agree too."""
    work = root / "folds"
    work.mkdir()
    (work / "main.c").write_text("""
#define F __attribute__((noinline))
volatile int log;
F int one(int x) { return log += x; }
F int two(int x) { return log -= x; }
F int first(int x) { return one(x) + 0x1234; }
F int same(int x) { return one(x) + 0x1234; }
F int other(int x) { return two(x) + 0x1234; }
int start(void) { return first(1) + same(2) * 3 + other(3) * 5; }
""")
    run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-ffunction-sections", "-c", "main.c", "-o", "main.obj", where=work)
    args = ["/nodefaultlib", "/entry:start", "/subsystem:console", "/out:app.exe", "main.obj"]
    for linker in LINKERS:
        run(LINKERS[linker], "/opt:ref,icf", *args, where=work)
        expect(work, f"the folded program of {linker}", True, "app.exe", ["/opt:ref,icf", *args])
        expect(work, f"folding by {linker} without leave", False, "app.exe", ["/opt:ref,noicf", *args])
        image = Image(work / "app.exe")
        text, start, size, _ = image.sections[".text"]
        code = image.raw[start:start + size]
        # `first` and `other` are the two functions that contain the number.
        calls = [i for i in range(size - 5) if code[i] == 0xE8]
        target = lambda i: i + 5 + int.from_bytes(code[i + 1:i + 5], "little", signed=True)
        entry = image.number(image.optional + 16) - text
        first, same, other = [i for i in calls if i > entry][:3]
        assert target(first) == target(same) != target(other), linker
        wrong = image.add(start + other + 1, target(first) - target(other))
        (work / "bad.exe").write_bytes(wrong)
        expect(work, f"{linker} with functions folded that call different ones", False, "bad.exe", ["/opt:ref,icf", *args])
    return f"folds: {2 * len(LINKERS)} programs rejected"


def weak_calls(root):
    """GCC writes `if (f) return f(1);` for a weak `f` with a direct call, which never runs if nothing defines `f`."""
    work = root / "weak-calls"
    work.mkdir()
    source = """.text
.globl start
start: cmpq $0, .refptr.f(%rip)
je 1f
CALL
1: movl $7, %eax
ret
.weak f
.section .rdata$.refptr.f,"dr",discard,.refptr.f
.globl .refptr.f
.refptr.f: .quad f
"""
    for name, text in {"main": source.replace("CALL", "jmp f"), "called": source.replace("CALL", "call f"),
                       "address": source.replace("CALL", "leaq f(%rip), %rax"), "zero": ".globl f\n.set f, 0\n",
                       "sixteen": ".globl f\n.set f, 16\n"}.items():
        (work / f"{name}.s").write_text(text)
        run(CLANG, "--target=x86_64-w64-windows-gnu", "-c", f"{name}.s", "-o", f"{name}.o", where=work)
    count = 0
    for linker, path in LINKERS.items():
        link = path.with_name("ld.lld")
        for name in "main", "called":
            args = ["-m", "i386pep", "-e", "start", "-o", "app.exe", f"{name}.o"]
            run(link, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            expect(work, f"{name} by {linker}", True, "app.exe", args, "ld.lld")
            image = Image(work / "app.exe")
            _, start, size, _ = image.sections[".text"]
            field = image.raw.index(b"\xe9" if name == "main" else b"\xe8", start, start + size) + 1
            opcode = bytearray(image.raw)
            opcode[field - 1] = 0x90
            for change, raw in {"another distance": image.add(field, 16), "another opcode": opcode}.items():
                (work / "bad.exe").write_bytes(raw)
                expect(work, f"{name} by {linker} with {change}", False, "bad.exe", args, "ld.lld")
                count += 1
            # A file that defines it as zero could mean a call that runs. The claim is not about that.
            outside(work, f"{name} by {linker} with a definition", [*args, "zero.o"], "f, which a file defines as zero", "ld.lld")
            # Only zero, only calls, and only out of reach.
            expect(work, f"{name} by {linker} with another definition", False, "app.exe", [*args, "sixteen.o"], "ld.lld")
            expect(work, f"{name} by {linker} for a defined address", False, "app.exe", [*args[:-1], "address.o", "zero.o"], "ld.lld")
            # LLD doesn't know this option.
            expect(work, f"{name} by {linker} with a definition below 2 GiB", False, "app.exe",
                   [*args, "zero.o", "--disable-large-address-aware"], "ld")
            near = [*args, "zero.o", "--image-base", "0x10000000"]
            near[near.index("app.exe")] = "near.exe"
            run(link, *near, where=work, env={**os.environ, "BALD_CACHE": "0"})
            if "outside" in expect(work, f"{name} by {linker} with a near definition", True, "near.exe", near, "ld.lld").stdout:
                ERRORS.append(f"{work.name}: a call by {linker} that reaches zero is outside the claim")
            # The address itself has to be right.
            expect(work, f"{name} by {linker} for an address", False, "app.exe", [*args[:-1], "address.o"], "ld.lld")
            count += 4
    return f"weak calls: {count + far_calls(work)} changes rejected"


def far_calls(work):
    """On ARM64 such a call goes to a jump to address zero, each linker's own."""
    (work / "far.s").write_text(".globl start\n.text\nstart: bl f\n b f\n ret\n.weak f\n")
    (work / "far-zero.s").write_text(".globl f\n.set f, 0\n")
    for name in "far", "far-zero":
        run(CLANG, "--target=aarch64-w64-windows-gnu", "-c", f"{name}.s", "-o", f"{name}.o", where=work)
    count = 0
    (work / "lean").mkdir()
    (work / "lean/ld.lld").symlink_to(REPLAY.with_name("PeLinkMain"))
    for linker, link in {**{linker: path.with_name("ld.lld") for linker, path in LINKERS.items()}, "Lean": work / "lean/ld.lld"}.items():
        for base in "0x140000000", "0x180000000", "0x10000000", "0x10000":
            args = ["-m", "arm64pe", "-e", "start", "--image-base", base, "-o", "app.exe", "far.o"]
            run(link, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
            expect(work, f"calls on ARM64 at {base} by {linker}", True, "app.exe", args, "ld.lld")
            image = Image(work / "app.exe")
            _, start, size, _ = image.sections[".text"]
            jump = image.raw.find((0xD61F0200).to_bytes(4, "little"), start, start + size)
            changes = {"another place": (start, 1), "another return": (start, 1 << 31)}
            if jump >= 0:
                changes |= {"another jump": (jump, 1 << 5), "another address": (jump - 8, 1 << 5), "another register": (jump - 4, 1)}
            elif base != "0x10000":
                ERRORS.append(f"{work.name}: no jump by {linker} at {base}")
            for change, (at, bit) in changes.items():
                raw = bytearray(image.raw)
                raw[at:at + 4] = (int.from_bytes(raw[at:at + 4], "little") ^ bit).to_bytes(4, "little")
                (work / "bad.exe").write_bytes(raw)
                expect(work, f"calls on ARM64 at {base} by {linker} with {change}", False, "bad.exe", args, "ld.lld")
                count += 1
            # With a definition the call can run.
            if base == "0x140000000":
                expect(work, f"calls on ARM64 by {linker} of a defined zero", False, "app.exe", [*args, "far-zero.o"], "ld.lld")
                count += 1
    return count


# Sections of tables that nothing refers to, and whether GNU ld's scripts keep them (`KEEP`).
UNUSED = {**dict.fromkeys((".ctors", ".ctor", ".ctors.65000", ".dtors", ".dtor", ".dtors.65000", ".jcr", ".rdata_runtime_pseudo_reloc",
                           ".gcc_except_table", ".CRT$XCU", ".CRT$XIU", ".CRT$XLB", ".CRT$XPU", ".CRT$XTU", ".tls", ".tls$x"), True),
          ".fuzz": False, ".fuzz$b": False, ".init_array": False}


def unused(root):
    """Called `ld`, linkers drop the unused members of a table that the program made itself. All others have to stay."""
    marker = (0x5CA1AB1E).to_bytes(4, "little")
    count = 0
    for machine, gnu, emulation, word in (("x64", "x86_64-w64-mingw32-ld", "i386pep", "long long"), ("x86", "i686-w64-mingw32-ld", "i386pe", "int")):
        for number, (section, stays) in enumerate(UNUSED.items()):
            work = root / f"unused-{machine}-{number}"
            work.mkdir()
            # The template of thread-local storage can be written to, and the others here are constant.
            const = "" if section.startswith(".tls") else "const"
            for name, value in ("first", 1), ("second", 0x5CA1AB1E):
                use = f"int start(void) {{ return *({const} {word} volatile *)&first; }}" if name == "first" else ""
                (work / f"{name}.c").write_text(f'__attribute__((used, section("{section}"))) {const} {word} {name} = {value}; {use}')
                run(CLANG, f"--target={MACHINES[machine]}-w64-mingw32", "-O1", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
            start = ["-m", emulation, "-e", "_start" if machine == "x86" else "start", "--gc-sections"]
            for linker, program in ("gnu", gnu), ("bald", LINKERS["bald"]), ("lean", REPLAY.with_name("PeLinkMain")):
                if linker != "gnu":
                    (work / linker).mkdir()
                    called = work / linker / "ld"
                    called.symlink_to(Path(program).resolve())
                    program = called
                # Without a directory there is no template, and the Lean linker says so.
                if linker == "lean" and section.startswith(".tls"):
                    continue
                args = [*start, "first.o", "second.o", "-o", f"{linker}.exe"]
                run(program, *args, where=work, env={**os.environ, "BALD_CACHE": "0"})
                # The Lean linker drops nothing.
                if linker != "lean" and (marker in (work / f"{linker}.exe").read_bytes()) != stays:
                    ERRORS.append(f"{linker} {machine}: {section} {'is gone' if stays else 'stays'} though nothing refers to it")
                if section.startswith(".tls"):
                    continue
                # GNU ld makes constants of some of these writable, or pads them.
                if linker != "gnu":
                    expect(work, f"{linker} {machine}: unused {section}", True, f"{linker}.exe", args, "ld")
                # Of this one, only code tells which parts are needed.
                if section == ".gcc_except_table":
                    continue
                # The same command, but the linker never saw the second file.
                run(program, *start, "first.o", "-o", f"{linker}-less.exe", where=work, env={**os.environ, "BALD_CACHE": "0"})
                found = expect(work, f"{linker} {machine}: {section} left out", not stays, f"{linker}-less.exe",
                               [*start, "first.o", "second.o", "-o", f"{linker}-less.exe"], "ld")
                if stays and "second.o" not in found.stdout:
                    ERRORS.append(f"{linker} {machine}: {section} left out is refused for another reason: {found.stdout}")
                count += 1
    return f"{count} links with unused members of tables"


def main():
    os.environ["PATH"] += f"{os.pathsep}{arm64_windows.llvm_mingw()}"
    needed = [CLANG, "llvm-ar", *(f"{clang}-w64-mingw32-windres" for clang in MACHINES.values())]
    if missing := [t for t in needed if not shutil.which(t)] + [str(p) for p in (REPLAY, RUNTIME, *LINKERS.values()) if not p.exists()]:
        sys.exit(f"missing tools: {', '.join(missing)}")
    with tempfile.TemporaryDirectory(prefix="pe-link-meaning-") as temporary, ThreadPoolExecutor(3) as pool:
        root = Path(os.environ.get("KEEP") or temporary)
        jobs = [pool.submit(damages, root, m, linker) for m in MACHINES for linker in LINKERS]
        jobs += [pool.submit(edits, root, m, linker, i) for m in MACHINES for linker, i in (("lld", False), ("bald", False), ("bald", True))]
        jobs += [pool.submit(moves, root, m) for m in MACHINES]
        jobs += [pool.submit(test, root) for test in (tables, malformed, declarations, directives, definitions, folds, weak_calls, unused)]
        for job in jobs:
            print(job.result(), flush=True)
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
