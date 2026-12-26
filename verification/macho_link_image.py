"""Check images from LLD and Bald with the Lean image checker.

The checker must accept each image and read the same sections, symbols,
pointers and exports in it as LLVM's tools. It must reject each damaged
copy for the right reason.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent

CHECKER = Path(os.environ["LEAN_PATH"]) / "MachoLinkImageMain"
CLANG = os.environ.get("CLANG", "clang")
# Leave no slack for relinks, as in the other comparisons with LLD.
ENV = {**os.environ, "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL": "0"}

PROGRAM = r"""
extern int printf(const char *, ...);
extern int ext;
extern char bytes[];
extern int missing __attribute__((weak_import));
int *imported = &ext;
/* Addends beyond the pointer's own field need larger import records. */
char *further = bytes + MIDDLE;
char *furthest = bytes + FAR;
int *maybe = &missing;
static int zeroed[3000];
int number = 3;
int *local = &number;
int common[7];
__attribute__((weak)) int shared(int x) { return x + zeroed[x]; }
__attribute__((visibility("hidden"))) int concealed(int x) { return x * 3; }
int (*table[])(int) = {shared, concealed};
_Thread_local int counter = 5;
_Thread_local int cleared;
__attribute__((constructor)) static void before(void) { number++; }
__attribute__((destructor)) static void after(void) { number--; }
/* Bald leaves out of a program's exports what rustc named, unless it is weak. */
int first(void) __asm__("__RNvCs5WqGp7zLRnA_7_rustc5first");
int first(void) { return number; }
int second(void) __asm__("__ZN4core6second17h0123456789abcdefE.llvm.77");
int second(void) { return number; }
__attribute__((weak)) int merged(void) __asm__("__RNvCs5WqGp7zLRnA_7_rustc6merged");
int merged(void) { return number; }
int main(int argc, char **argv) {
  counter += argc + cleared;
  return printf("%d %d", *imported + *local, table[argc & 1](common[0]) + counter);
}
"""
LIBRARY = r"""
extern int other(int);
extern int value;
int answer = 42;
int *pointer = &answer, *foreign = &value;
_Thread_local int local_to_thread = 9;
__attribute__((weak)) int replaceable(void) { return 1; }
int prefix(void) { return other(answer); }
int prefix_longer(void) { return replaceable() + local_to_thread; }
int pre(void) { return prefix() + prefix_longer(); }
"""
CXX = r"""
#define INLINE inline __attribute__((noinline))
struct Base { virtual ~Base(); virtual int go(int); };
struct Derived : Base { int go(int) override; };
template <class T> INLINE T twice(T x) { static T last; T y = last; last = x; return x + y; }
int Base::go(int x) { return twice(x); }
Base::~Base() {}
int Derived::go(int x) { if (x > 5) throw x; return x; }
Base *make() { static Derived d; return &d; }
extern "C" int main(int argc, char **) {
  try { return make()->go(argc); } catch (int e) { return twice(e); }
}
"""
STATIC = r"""
static int cell; int *slot = &cell;
__attribute__((noreturn)) void start(void) { for (;;) ++*slot; }
"""
SYSTEM = ["_printf", "_ext", "_bytes", "_missing", "dyld_stub_binder", "__tlv_bootstrap", "_other", "_value",
          "___cxa_atexit", "___cxa_begin_catch", "___cxa_end_catch", "___cxa_throw", "___cxa_allocate_exception",
          "___cxa_guard_acquire", "___cxa_guard_release", "___cxa_pure_virtual", "___gxx_personality_v0",
          "__ZTIi", "__ZdlPv", "__ZTVN10__cxxabiv117__class_type_infoE", "__ZTVN10__cxxabiv120__si_class_type_infoE",
          "__Unwind_Resume", "___clang_call_terminate", "__ZdlPvm", "__ZSt9terminatev"]
ARCHES = ("arm64", "x86_64")


def run(command, **kwargs):
    done = subprocess.run([str(c) for c in command], text=True, capture_output=True, **kwargs)
    if done.returncode:
        raise RuntimeError(f"{' '.join(map(str, command))}\n{done.stdout}{done.stderr}")
    return done.stdout


def stub(path, install, symbols):
    targets = "[ arm64-macos, arm64e-macos, x86_64-macos ]"
    path.write_text(f"--- !tapi-tbd\ntbd-version: 4\ntargets: {targets}\ninstall-name: {install}\n"
                    f"exports:\n  - targets: {targets}\n    symbols: [ {', '.join(symbols)} ]\n...\n")


def objects(work):
    """Compile each source for each architecture."""
    stub(work / "System.tbd", "/usr/lib/libSystem.B.dylib", SYSTEM)
    stub(work / "Extra.tbd", "/usr/lib/libextra.dylib", ["_extra"])
    jobs = []
    for arch in ARCHES:
        for name, text, flags in (
                ("small.c", PROGRAM, ["-DMIDDLE=9", "-DFAR=200"]),
                ("middle.c", PROGRAM, ["-DMIDDLE=9", "-DFAR=70000"]),
                ("large.c", PROGRAM, ["-DMIDDLE=70000", "-DFAR=0x500000000l"]),
                ("library.c", LIBRARY, []),
                ("cxx.cpp", CXX, ["-O1"]),
                ("static.c", STATIC, ["-O1"])):
            source = work / name
            source.write_text(text)
            out = work / f"{source.stem}.{arch}.o"
            jobs.append([CLANG, "-target", f"{arch}-apple-macos10.13", "-c", *flags, source, "-o", out])
    # Upstream Clang signs no pointers, but arm64e images need none signed.
    jobs.append([CLANG, "-target", "arm64e-apple-macos14", "-c", work / "library.c", "-o", work / "library.arm64e.o"])
    with ThreadPoolExecutor() as pool:
        list(pool.map(run, jobs))


# The name, its input, the oldest system, more arguments, and the linkers
# to use when not both.
OLD, MIDDLE, NEW = "10.13", "11.0", "14.0"
CASES = [
    *((f"{source}-{version}", source, version, [], None)
      for source in ("small", "middle", "large", "cxx") for version in (OLD, MIDDLE, NEW)),
    *((f"dylib-{version}", "library", version, ["-dylib", "-install_name", "@rpath/lib.dylib", "-current_version", "3.2.1",
                                                "-compatibility_version", "2"], None) for version in (OLD, NEW)),
    ("opcodes-new", "small", NEW, ["-no_fixup_chains"], None),
    ("bundle", "library", NEW, ["-bundle"], None),
    ("bundle-old", "library", OLD, ["-bundle"], None),
    ("strip", "cxx", NEW, ["-dead_strip", "-x"], None),
    ("options", "small", NEW, ["-rpath", "@loader_path/x", "-stack_size", "0x100000", "-headerpad", "0x800",
                               "-sectcreate", "__TEXT", "__note", "Extra.tbd"], None),
    ("reexport", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-reexport_library", "Extra.tbd"], None),
    ("weak-library", "small", NEW, ["-weak_library", "Extra.tbd"], None),
    ("flat", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-flat_namespace"], None),
    ("lookup", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-undefined", "dynamic_lookup"], None),
    ("alias", "small", NEW, ["-alias", "_shared", "_other_name"], None),
    ("exports", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-exported_symbol", "_pre*"], None),
    ("umbrella", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-umbrella", "Whole"], None),
    ("init", "library", NEW, ["-dylib", "-install_name", "/lib/a.dylib", "-init", "_pre"], ["bald"]),
    ("incremental", "small", NEW, ["--incremental", "--no-fork"], ["bald"]),
    # A program with a fixed address stores its own addresses without fixups.
    ("fixed", "small", OLD, ["-no_pie"], ["bald"]),
    ("fixed-new", "small", NEW, ["-no_pie", "-no_fixup_chains"], ["bald"]),
    ("static", "static", NEW, ["-static", "-e", "_start"], ["bald"]),
    # Its slots have no indirect symbols.
    ("static-incremental", "static", NEW, ["-static", "-e", "_start", "--incremental", "--no-fork"], ["bald"]),
]


def links(work, linkers):
    jobs = []
    for name, source, version, extra, only in CASES:
        for arch in ARCHES:
            for linker, command in linkers.items():
                if only and linker not in only:
                    continue
                out = work / f"{name}.{arch}.{linker}"
                jobs.append([*command, "-arch", arch, "-platform_version", "macos", version, version, "-o", out,
                             f"{source}.{arch}.o", *([] if name == "static" else ["System.tbd"]), *extra])
    jobs.append([*linkers["bald"], "-arch", "arm64e", "-platform_version", "macos", NEW, NEW, "-dylib", "-install_name",
                 "/lib/e.dylib", "-o", work / "dylib.arm64e.bald", "library.arm64e.o", "System.tbd"])
    with ThreadPoolExecutor() as pool:
        list(pool.map(lambda job: run(job, cwd=work, env=ENV), jobs))
    return sorted(job[job.index("-o")+1] for job in jobs)


def dump(image):
    """What the checker reads, as rows by the kind of fact."""
    rows = {}
    for line in run([CHECKER, "--dump", image]).splitlines():
        kind, *fields = line.split("\t")
        rows.setdefault(kind, []).append(fields)
    return rows


def llvm_sections(image):
    text = run(["llvm-readobj", "--sections", image])
    number = r"(0x[0-9A-F]+)"
    found = re.findall(rf"Name: (\S*) \(.*\n\s+Segment: (\S*) \(.*\n\s+Address: {number}\n\s+Size: {number}\n"
                       r"\s+Offset: (\d+)\n\s+Alignment: (\d+)\n(?:.*\n)*?"
                       rf"\s+Reserved1: {number}\n\s+Reserved2: {number}", text)
    return [(segment, name, int(address, 16), int(size, 16), int(offset), 2**int(align), int(one, 16), int(two, 16))
            for name, segment, address, size, offset, align, one, two in found]


def llvm_symbols(image):
    text = run(["llvm-readobj", "--symbols", image])
    found = re.findall(r"Name: (.*) \(\d+\)\n(\s+Extern\n)?(\s+PrivateExtern\n)?\s+Type: (\w+) \(.*\n"
                       r"\s+Section: .*\((0x[0-9A-F]+)\)\n.*\n\s+Flags \[ \((0x[0-9A-F]+)\)\n(?:.*\n)*?\s+Value: (0x[0-9A-F]+)", text)
    return [(name, bool(external), bool(hidden), kind, int(section, 16), int(value, 16))
            for name, external, hidden, kind, section, _, value in found]


def llvm_exports(image):
    found = re.findall(r"^(?:0x([0-9A-F]+)|\[re-export\]) +(\S+)((?: \[\S+\])*)(?: \(from (\S+)\))?$",
                       run(["llvm-objdump", "--macho", "--exports-trie", image]), re.M)
    return sorted((name, int(address or "0", 16), "[weak_def]" in tags, "[per-thread]" in tags)
                  for address, name, tags, _ in found)


SPECIAL = {"flat-namespace": "flat", "weak": "weak", "this-image": "self", "main-executable": "main"}


def llvm_pointers(image, chained):
    """Address, stage, library, name, addend and optional, or a rebase."""
    if chained:
        out = []
        for line in run(["llvm-objdump", "--macho", "--dyld-info", image]).splitlines():
            if row := re.match(r"__\S+ +\S+ +0x([0-9A-F]+) +0x[0-9A-F]+ +(rebase|bind) +(.*)$", line):
                address, kind, rest = int(row[1], 16), row[2], row[3].split()
                if kind == "rebase":
                    out.append((address, "start", "rebase", int(rest[0], 16)))
                else:
                    addend, library, name = rest[:3]
                    out.append((address, "start", library, name, int(addend, 16), "import)" in rest))
        return sorted(out)
    text = run(["llvm-objdump", "--macho", "--rebase", "--bind", "--lazy-bind", "--weak-bind", image])
    place = r"^__\S+ +\S+ +0x([0-9A-F]+) +"
    part = {name: body for name, body in re.findall(r"^(Rebase|Bind|Lazy bind|Weak bind) table:\n((?:.+\n?)*)", text, re.M)}
    out = [(int(a, 16), "start", "rebase", None) for a in re.findall(place + r"pointer$", part["Rebase"], re.M)]
    out += [(int(a, 16), "start", library, name, int(addend), bool(weak)) for a, addend, library, name, weak in
            re.findall(place + r"pointer +(-?\d+) (\S+) +(\S+)( \(weak_import\))?$", part["Bind"], re.M)]
    out += [(int(a, 16), "call", library, name, 0, bool(weak)) for a, library, name, weak in
            re.findall(place + r"(\S+) +(\S+)( \(weak_import\))?$", part["Lazy bind"], re.M)]
    out += [(int(a, 16), "shared", "weak", name, int(addend), False) for a, addend, name in
            re.findall(place + r"pointer +(-?\d+) +(\S+)$", part["Weak bind"], re.M)]
    return sorted(out, key=repr)


def same(image, what, ours, theirs):
    if ours != theirs:
        rows = "\n".join(map(str, [r for r in ours if r not in theirs] + ["-- LLVM:"] + [r for r in theirs if r not in ours]))
        raise AssertionError(f"{image.name}: {what} differ from LLVM's:\n{rows}")


def compare(image):
    """Read the image with LLVM's tools and with the checker."""
    facts = dump(image)
    number = lambda text: int(text, 16)
    same(image, "sections", [(r[0], r[1], *map(number, (r[2], r[3], r[4], r[5], r[7], r[8]))) for r in facts["section"]],
         llvm_sections(image))
    symbols = []
    for name, tags, _, place, *rest in facts.get("symbol", []):
        kind, section, value = {"undefined": lambda: ("Undef", 0, 0), "absolute": lambda: ("Abs", 0, number(rest[0])),
                                "inside": lambda: ("Section", int(rest[0])+1, number(rest[1]))}[place]()
        symbols.append((name, "e" in tags, "h" in tags, kind, section, value))
    same(image, "symbols", symbols, llvm_symbols(image))
    exports = sorted((name, 0 if kind == "reexport" else number(rest[0]), weak == "weak", kind == "threadLocal")
                     for name, weak, kind, *rest in facts.get("export", []))
    same(image, "exports", exports, llvm_exports(image))

    chained = any(r[0] == "chained fixups" for r in facts["table"])
    libraries = [re.sub(r"\..*", "", r[1].rsplit("/", 1)[-1]) for r in facts.get("library", [])]
    pointers = []
    for address, stage, _, kind, *rest in facts.get("pointer", []):
        address, stage = number(address), stage.split()[0]
        if kind == "rebase":
            pointers.append((address, stage, "rebase", number(rest[0]) if chained else None))
        else:
            library, name, addend, optional = rest
            library = libraries[int(library)] if library.isdigit() else library
            pointers.append((address, stage, library, name, int(addend), optional == "optional"))
    theirs = [(*r[:2], SPECIAL.get(r[2], r[2]), *r[3:]) for r in llvm_pointers(image, chained)] if ".arm64e." not in image.name else None
    if theirs is None:  # LLVM 18 does not read the pointers of arm64e.
        return
    if image.name.startswith("large-14"):
        # LLVM 18 takes names from the wrong field of the largest import records.
        assert any(r[3:5] == ("_bytes", 0x500000000) for r in pointers), pointers
        pointers, theirs = ([(*r[:3], *r[4:5]) for r in rows] for rows in (pointers, theirs))
    same(image, "pointers", sorted(pointers, key=repr), sorted(theirs, key=repr))


class Image:
    """A copy of an image to damage, with its parts by name."""

    def __init__(self, path):
        self.bytes = bytearray(path.read_bytes())
        facts = dump(path)
        self.tables = {r[0]: (int(r[1], 16), int(r[2], 16)) for r in facts["table"]}
        self.pointers = facts.get("pointer", [])
        self.sections, self.segments, self.commands = {}, {}, {}
        at = 32
        for _ in range(self.number(16)):
            code, size = self.number(at), self.number(at+4)
            self.commands.setdefault(code, at)
            if code == 0x19:
                self.segments[self.name(at+8)] = at
                for i in range(self.number(at+64)):
                    self.sections[self.name(at+72+80*i)] = at+72+80*i
            at += size

    def name(self, at):
        return bytes(self.bytes[at:at+16]).rstrip(b"\0").decode()

    def number(self, at, size=4):
        return int.from_bytes(self.bytes[at:at+size], "little")

    def put(self, at, value, size=4):
        self.bytes[at:at+size] = (value % 2**(8*size)).to_bytes(size, "little")

    def add(self, at, value, size=4):
        self.put(at, self.number(at, size)+value, size)

    def content(self, section):
        """Where the file has the contents of a section."""
        return self.number(self.sections[section]+48)

    def row(self, name):
        """The row of a symbol."""
        rows, size = self.tables["symbols"]
        names = self.tables["names"][0]
        for at in range(rows, rows+size, 16):
            start = names+self.number(at)
            if self.bytes[start:self.bytes.index(0, start)] == name.encode():
                return at
        raise KeyError(name)


# An error, as a regular expression, and a change that has to cause it. These suit every image.
GENERAL = [
    ("not a 64-bit", lambda i: i.put(0, 0xfeedface)),
    ("unknown processor", lambda i: i.put(4, 7)),
    ("file type 1", lambda i: i.put(12, 1)),
    ("reserved field", lambda i: i.put(28, 1)),
    ("load command at", lambda i: i.add(16, 1)),
    ("the load commands end at", lambda i: i.add(20, 8)),
    ("load command at", lambda i: i.put(36, 0)),
    ("unknown load command", lambda i: i.put(i.commands[0x1b], 0x77)),
    ("repeated LC_SYMTAB", lambda i: (i.put(i.commands[0x1b], 2))),
    ("names segment __OTHER", lambda i: i.bytes.__setitem__(slice(i.sections["__data"]+16, i.sections["__data"]+24), b"__OTHER\0")),
    ("two segments overlap in memory", lambda i: i.add(i.segments["__LINKEDIT"]+24, -i.page, 8)),
    ("two segments overlap in the file", lambda i: i.add(i.segments["__LINKEDIT"]+40, -0x1000, 8)),
    ("segment __TEXT does not fit", lambda i: i.put(i.segments["__TEXT"]+32, 16, 8)),
    ("segment __LINKEDIT does not start on a page", lambda i: i.add(i.segments["__LINKEDIT"]+24, 8, 8)),
    ("segment __DATA has access", lambda i: i.put(i.segments["__DATA"]+56, 1)),
    ("no segment maps the header", lambda i: i.put(i.segments["__TEXT"]+60, 4)),
    ("section __data is misplaced", lambda i: i.add(i.sections["__data"]+48, 8)),
    ("section __data is misplaced", lambda i: i.put(i.sections["__data"]+52, 20)),
    ("is misplaced in __DATA", lambda i: i.put(i.sections["__data"]+32, 0, 8)),
    ("two sections overlap", lambda i: i.add(i.sections["__text"]+40, 16, 8)),
    ("__LINKEDIT is not the last", lambda i: i.bytes.extend(bytes(16))),
    ("__LINKEDIT is not the last", lambda i: i.put(i.commands[0x26]+8, 64)),
    ("two tables overlap", lambda i: i.put(i.commands[2]+16, i.number(i.commands[2]+8))),
    ("needs or forbids an entry point", lambda i: i.put(12, 8)),
    ("is not writable", lambda i: i.put(i.segments["__DATA"]+60, 1)),
    ("symbols: symbol _pre names section 99", lambda i: i.put(i.row(i.defined)+5, 99, 1)),
    ("is outside its section", lambda i: i.add(i.row(i.defined)+8, 2**30, 8)),
    ("unterminated name", lambda i: i.put(i.row(i.defined), 2**24)),
    ("is not exported at", lambda i: i.add(i.row(i.defined)+8, 4, 8)),
    ("or not as weak", lambda i: i.put(i.row(i.defined)+6, 0x80)),
    ("wrong group", lambda i: i.put(i.row(i.defined)+4, 0xe, 1)),
    ("the symbol groups leave out", lambda i: i.add(i.commands[0xb]+28, -1)),
    ("the symbol groups are not in order", lambda i: i.add(i.commands[0xb]+24, 1)),
    ("indirect symbol 0 names row", lambda i: i.put(i.tables["indirect symbols"][0], 5000)),
    ("does not hold what its indirect symbol says", lambda i: i.put(i.tables["indirect symbols"][0]+4*i.number(i.sections[i.slots]+68), 0)),
    ("does not jump through", lambda i: i.add(i.content("__stubs")+i.offset, i.step)),
    ("does not jump through", lambda i: i.put(i.sections["__stubs"]+68, i.number(i.sections["__stubs"]+68)+1)),
    ("weak definitions or bindings", lambda i: i.put(24, i.number(24) & ~0x8000)),
    ("weak definitions or bindings", lambda i: i.put(24, i.number(24) & ~0x10000)),
    ("thread-local variables", lambda i: i.put(24, i.number(24) & ~0x800000)),
    ("the flags disagree with the loader", lambda i: i.put(24, i.number(24) & ~4)),
    ("exports: the export at .* has size", lambda i: i.put(i.tables["exports"][0], 0x7f, 1)),
    ("not in the symbol table", lambda i: i.put(i.row(i.imported)+6, 0x140 ^ i.number(i.row(i.imported)+6, 2) & 0x40, 2)),
    ("its library is not loaded", lambda i: i.put(i.row(i.imported)+6, 0x900, 2)),
]
PROGRAMS = [
    ("the entry point is not code", lambda i: i.put(i.commands[0x80000028]+8, 0, 8)),
    ("no loader starts it", lambda i: i.put(i.commands[0xe]+12, ord("x"), 1)),
    ("the first page of a program is mapped", lambda i: (i.put(i.segments["__PAGEZERO"]+56, 1), i.put(i.segments["__PAGEZERO"]+60, 1))),
    ("section __common is misplaced", lambda i: i.put(i.zero, 1, 1)),
]
# An image that leaves out the names must say so by strength and by file type.
MANGLED = [
    ("rustc5first is not exported at .* or not as weak", lambda i: i.put(i.row("__RNvCs5WqGp7zLRnA_7_rustc5first")+6, 0x80)),
    ("rustc6merged is not exported at .* or not as weak", lambda i: i.put(i.row("__RNvCs5WqGp7zLRnA_7_rustc6merged")+6, 0)),
]
CHAINED = [
    ("another number of segments", lambda i: i.add(i.starts, 1)),
    ("unknown version", lambda i: i.put(i.chains, 1)),
    ("unknown import format", lambda i: i.put(i.chains+20, 9)),
    ("the tables of the chained fixups overlap", lambda i: i.add(i.chains+16, 4000)),
    ("another page size", lambda i: i.put(i.described+4, 0x2000, 2)),
    ("unknown chained pointer format", lambda i: i.put(i.described+6, 40, 2)),
    ("for another processor", lambda i: i.put(i.described+6, 12, 2)),
    ("start elsewhere", lambda i: i.add(i.described+8, 0x1000, 8)),
    ("chains cover more pages", lambda i: (i.put(i.described, 40), i.put(i.described+20, 5, 2))),
    ("a chain of", lambda i: i.put(i.described+22, 0x8000, 2)),
    ("a chain leaves its page|no stored pointer", lambda i: i.put(i.fixup+6, 0xfff8, 2)),
    ("has no import", lambda i: i.put(i.fixup, 5000, 3)),
    ("has unknown bits", lambda i: i.put(i.fixup+4, 1, 1)),
    ("unknown library ordinal", lambda i: i.put(i.imports, 0xf5, 1)),
    ("bound to a library that is not loaded", lambda i: i.put(i.imports, 5, 1)),
    ("not in the symbol table", lambda i: i.put(i.imports, 0xff, 1)),
    ("truncated chained fixups", lambda i: i.put(i.commands[0x80000034]+12, 8)),
]
OPCODES = [
    ("unknown rebase opcode", lambda i: i.put(i.tables["rebase"][0], 0xf0, 1)),
    ("unknown rebase type", lambda i: i.put(i.tables["rebase"][0], 0x12, 1)),
    ("opcodes after the end", lambda i: i.put(i.tables["rebase"][0], 0, 1)),
    ("opcodes after the end", lambda i: i.put(i.tables["bind"][0], 0, 1)),
    ("unknown binding opcode", lambda i: i.put(i.tables["bind"][0], 0xd0, 1)),
    ("before it sets", lambda i: i.put(i.tables["bind"][0], 0x90, 1)),
    ("names a library", lambda i: i.put(i.tables["weak bind"][0], 0x11, 1)),
    ("repeated fixups or exports", lambda i: i.put(i.commands[0x1b], 0x80000022)),
]
LAZY = [
    ("does not start at its helper", lambda i: i.add(i.content("__la_symbol_ptr"), 1)),
    ("does not start at its helper", lambda i: i.add(i.content("__stub_helper")+i.helper, 1)),
]


def damaged(work, path):
    """Every change to one image, with the error that it should cause."""
    arm = ".arm64." in path.name
    changes = list(GENERAL)
    if path.name.startswith("small"):
        changes += PROGRAMS + MANGLED
        if arm:
            changes.append(("a fixed address", lambda i: i.put(24, i.number(24) & ~0x200000)))
    probe = Image(path)
    if "chained fixups" in probe.tables:
        changes += CHAINED
    else:
        changes += OPCODES
    if "__la_symbol_ptr" in probe.sections:
        changes += LAZY
    jobs = []
    for number, (error, change) in enumerate(changes):
        image = Image(path)
        image.defined, image.imported = ("_number", "_ext") if path.name.startswith("small") else ("_pre", "_value")
        error = error.replace("_pre", image.defined)
        image.slots = "__got" if "__got" in image.sections else "__la_symbol_ptr"
        image.page = 0x4000 if arm else 0x1000
        # The displacement of the jump in a stub.
        image.offset, image.step = (4, 1 << 10) if arm else (2, 8)
        image.helper = 24+8 if arm else 16+1
        if "chained fixups" in image.tables:
            image.chains = image.tables["chained fixups"][0]
            image.starts, image.imports = (image.chains+image.number(image.chains+at) for at in (4, 8))
            image.described = next(image.starts+at for i in range(image.number(image.starts))
                                   if (at := image.number(image.starts+4+4*i)))
            image.fixup = image.content("__got")
        if "__common" in image.sections:
            data, zero = image.segments["__DATA"], image.sections["__common"]
            image.zero = image.number(data+40, 8)+image.number(zero+32, 8)-image.number(data+24, 8)
            if image.zero >= sum(image.number(data+at, 8) for at in (40, 48)):
                continue  # Nothing of the section is in the file.
        change(image)
        out = work / f"{path.name}.damaged{number}"
        out.write_bytes(image.bytes)
        jobs.append((out, number, error))
    return jobs


def reject(job):
    path, number, error = job
    done = subprocess.run([CHECKER, path], text=True, capture_output=True)
    if done.returncode != 1 or not re.search(error, done.stderr):
        return f"{path.name}: expected {error!r}, found {done.stderr.strip() or 'no error'!r}"


def uleb(value):
    out = bytearray()
    while True:
        value, low = value >> 7, value & 127
        out.append(low | (128 if value else 0))
        if not value:
            return bytes(out)


def trie(exports):
    """A trie with one letter on each edge and offsets of three bytes."""
    exports = dict(exports)
    paths = sorted({name[:n] for name in exports for n in range(len(name)+1)})
    heads = {p: uleb(len(exports[p]))+exports[p] if p in exports else b"\0" for p in paths}
    below = {p: [q for q in paths if q[:-1] == p and q] for p in paths}
    offsets, at = {}, 0
    for p in paths:
        offsets[p] = at
        at += len(heads[p])+1+5*len(below[p])
    return b"".join(heads[p]+bytes([len(below[p])])+b"".join(
        q[-1].encode()+bytes([0, offsets[q] & 127 | 128, offsets[q] >> 7 & 127 | 128, offsets[q] >> 14]) for q in below[p])
        for p in paths)


def with_trie(path, table):
    """An image with another export trie, at the end of the file."""
    image = Image(path)
    image.put(image.commands[0x80000033]+8, len(image.bytes))
    image.put(image.commands[0x80000033]+12, len(table))
    image.bytes += table
    linkedit = image.segments["__LINKEDIT"]
    image.add(linkedit+48, len(table), 8)
    image.put(linkedit+32, image.number(linkedit+48, 8), 8)
    return image


def tries(work, path):
    """Kinds of exports that the linkers do not write here, and bad tries."""
    own = [(name, uleb({"regular": 0, "threadLocal": 1}[kind] | (4 if weak == "weak" else 0))+uleb(int(value, 16)))
           for name, weak, kind, value in dump(path)["export"]]
    stub, code = (next(int(r[2], 16) for r in dump(path)["section"] if r[1] == name) for name in ("__stubs", "__text"))
    extra = [("_again", b"\x08\x01_printf\0", ["-", "reexport", "0", "_printf", "-"]),
             ("_own", b"\x0c\x01\0", ["weak", "reexport", "0", "_own", "-"]),
             # A thread-local, as Bald and Apple's linker write it.
             ("_each", b"\x09\x01\0", ["-", "reexport", "0", "_each", "thread"]),
             ("_choose", b"\x10"+uleb(stub)+uleb(code), ["-", "resolver", hex(stub), hex(code)]),
             ("_fixed", b"\x02"+uleb(0x1234), ["-", "absolute", "0x1234"])]

    good = work / "trie.good"
    good.write_bytes(with_trie(path, trie(own+[(name, content) for name, content, _ in extra])).bytes)
    found = {name: rest for name, *rest in dump(good)["export"]}
    for name, _, want in extra:
        if found[name] != want:
            raise AssertionError(f"export {name} is {found[name]} and not {want}")
    jobs = []
    for error, table in (
            ("the export trie does not end", b"\0\1_\0\0"),
            ("share a letter", b"\0\2_a\0\x0a_b\0\x0a"),
            ("or one is empty", b"\0\1\0\5\0\0"),
            ("truncated", b"\0\1_\0\x30"),
            ("unterminated name", b"\0\1_"),
            ("number too long", b"\0\1_\0"+b"\x80"*12),
            ("re-export from no library", trie(own+[("_x", b"\x08\0\0")])),
            ("export _x leads nowhere", trie(own+[("_x", b"\x08\x09\0")])),
            ("export _x leads nowhere", trie(own+[("_x", b"\0"+uleb(2**40))])),
            ("export _x leads nowhere", trie(own+[("_x", b"\1"+uleb(code))])),
            ("export _x leads nowhere", trie(own+[("_x", b"\x10"+uleb(stub)+uleb(2**40))])),
            ("unknown export flags", trie(own+[("_x", b"\x40\1")])),
            ("unknown export kind", trie(own+[("_x", b"\3\1")])),
            ("is not exported at", trie(own[1:]))):
        out = work / f"trie.{len(jobs)}"
        out.write_bytes(with_trie(path, table).bytes)
        jobs.append((out, len(jobs), error))
    return jobs


def spare(work, path):
    """An incremental link leaves room for stubs, which must stay empty."""
    image = Image(path)
    section = image.sections["__stubs"]
    size = image.number(section+40, 8)
    image.put(image.content("__stubs")+size-1, 1, 1)
    out = work / f"{path.name}.spare"
    out.write_bytes(image.bytes)
    return [(out, 0, "does not jump through")]


def signed(work, path):
    """Rewrite pointers of an arm64e image as signed ones."""
    image = Image(path)
    slot = image.content("__got")
    slot_address = image.number(image.sections["__got"]+32, 8)
    links = 0x7ff << 51
    # An import signed for its slot, as a stub with braa expects it.
    image.put(slot, image.number(slot, 8) & links | 3 << 62 | 1 << 48, 8)
    data = image.content("__data")
    address = image.number(image.sections["__data"]+32, 8)
    local = next(int(r[0], 16) for r in image.pointers if r[3] == "rebase" and int(r[0], 16) >= address)
    # A pointer to data signed with key DA and a constant.
    place = data+local-address
    image.put(place, image.number(place, 8) & links | 1 << 63 | 2 << 49 | 0x1234 << 32 | address, 8)
    stubs = image.sections["__stubs"]
    stub_address, stub = image.number(stubs+32, 8), image.content("__stubs")
    pages = (slot_address >> 12)-(stub_address >> 12)
    image.put(stubs+72, 24)  # Two old stubs make room for a longer one.
    plain = work / "signed.plain"
    code = [0x90000011 | (pages & 3) << 29 | (pages >> 2 & 0x7ffff) << 5, 0x91000231 | (slot_address & 0xfff) << 10,
            0xf9400230, 0xd71f0a11]
    for i, word in enumerate(code):
        image.put(stub+4*i, word)
    good = work / "signed.good"
    for number in (12, 9):  # Both forms agree on what these words mean.
        starts = image.tables["chained fixups"][0]
        starts += image.number(starts+4)
        for i in range(image.number(starts)):
            if at := image.number(starts+4+4*i):
                image.put(starts+at+6, number, 2)
        good.write_bytes(image.bytes)
        rows = {int(r[0], 16): r[1:] for r in dump(good)["pointer"]}
        assert rows[slot_address][1:3] == ["0 0x0 address", "bind"], rows[slot_address]
        assert rows[local][1:] == ["2 0x1234 -", "rebase", hex(address), "0x0"], rows[local]
    # The same stub with a pointer that is not signed for it.
    image.put(slot, image.number(slot, 8) & ~(1 << 48), 8)
    plain.write_bytes(image.bytes)
    return [(plain, 0, "does not jump through")]


def universal(work):
    """Check all views in table order, including a failure after a good slice."""
    lipo = shutil.which("llvm-lipo") or run([CLANG, "--print-prog-name=llvm-lipo"]).strip()
    images = [work / f"small-14.0.{arch}.lld" for arch in ARCHES]
    views = {struct.unpack_from("<I", p.read_bytes(), 4)[0]: run([CHECKER, "--dump", p]) for p in images}
    fat = work / "universal"
    jobs = []

    def malformed(data, error):
        path = work / f"universal.bad.{len(jobs)}"
        path.write_bytes(data)
        jobs.append((path, len(jobs), error))

    def damage(data, offset, replacement, error):
        damaged = bytearray(data)
        damaged[offset:offset+len(replacement)] = replacement
        malformed(damaged, error)

    for flags, magic, step in [(["-fat64"], 0xcafebabf, 32), ([], 0xcafebabe, 20)]:
        run([lipo, "-create", *flags, *images, "-output", fat])
        data = fat.read_bytes()
        assert struct.unpack_from(">II", data) == (magic, 2)
        cpus = [struct.unpack_from(">I", data, pos)[0] for pos in (8, 8+step)]
        assert set(cpus) == set(views)
        assert run([CHECKER, "--dump", fat]) == "".join(views[cpu] for cpu in cpus)

        word = ">Q" if step == 32 else ">I"
        width = struct.calcsize(word)
        end = 8 + 2*step
        second = 8 + step
        align = second + 8 + 2*width
        maximum = (1 << (8*width)) - 1
        start = struct.unpack_from(word, data, second+8)[0]
        assert struct.unpack_from(word, data, second+8+width)[0] == len(data)-start
        damage(data, second+8, struct.pack(word, end-1), "overlaps the header or table")
        damage(data, second+8, struct.pack(word, maximum), "exceeds file bounds")
        damage(data, second+8+width, struct.pack(word, maximum), "exceeds file bounds")
        damage(data, second+8+width, struct.pack(word, len(data)-start+1), "exceeds file bounds")
        damage(data, second+8+width, bytes(width), "slice 2 is empty")
        damage(data, align, struct.pack(">I", 0xffffffff), "excessive alignment")
        if step == 32:
            damage(data, second+28, struct.pack(">I", 1), "nonzero reserved field")

        # Put the last image on a 64 KiB boundary. The offset meets both
        # alignment requirements, but only exponent 15 is permitted.
        boundary = (start + 65535) & ~65535
        padded = bytearray(data[:start]) + bytes(boundary-start) + data[start:]
        struct.pack_into(word, padded, second+8, boundary)
        struct.pack_into(">I", padded, align, 15)
        aligned = work / "aligned"
        aligned.write_bytes(padded)
        assert run([CHECKER, "--dump", aligned]) == "".join(views[cpu] for cpu in cpus)
        damage(padded, align, struct.pack(">I", 16), "excessive alignment")

        # Repack the same images flush against the table and each other.
        # Reverse the rows so that the lower file offset comes last.
        packed = bytearray(data[:end])
        for pos in (8, second):
            offset = struct.unpack_from(word, data, pos+8)[0]
            length = struct.unpack_from(word, data, pos+8+width)[0]
            struct.pack_into(word, packed, pos+8, len(packed))
            struct.pack_into(">I", packed, pos+8+2*width, 0)
            packed.extend(data[offset:offset+length])
        packed[8:end] = packed[second:end] + packed[8:second]
        adjacent = work / "adjacent"
        adjacent.write_bytes(packed)
        assert run([CHECKER, "--dump", adjacent]) == "".join(views[cpu] for cpu in reversed(cpus))
        damage(packed, align, struct.pack(">I", 7), "slice 2 is misaligned")
        length = struct.unpack_from(word, packed, second+8+width)[0]
        damage(packed, second+8+width, struct.pack(word, length+1), "overlapping universal slices")
        damage(packed, second, packed[8:second], "overlapping universal slices")
        # A non-neighbouring alias, with a disjoint middle row.
        triple = bytearray(data)
        struct.pack_into(">I", triple, 4, 3)
        damage(triple, end, data[8:second], "overlapping universal slices")
        malformed(data[:end-1], "truncated universal table")

    single = work / "single"
    run([lipo, "-extract", "arm64", fat, "-output", single])
    assert struct.unpack_from(">II", single.read_bytes()) == (0xcafebabe, 1)
    assert run([CHECKER, "--dump", single]) == views[0x0100000c]

    # The last file is FAT32. Change only the second row or its payload.
    damage(data, 4, bytes(4), "empty universal file")
    damage(data, 28, data[8:16], "slice 2 .*architecture disagrees")
    damage(data, 28, struct.pack(">I", 7), "unsupported universal slice 2")
    subtype, start, size = struct.unpack_from(">III", data, 32)
    damage(data, 32, struct.pack(">I", subtype ^ (1 << 31)), "slice 2 .*architecture disagrees")
    # A readable image that fails Facts because __LINKEDIT no longer ends the slice.
    assert start + size == len(data)
    extended = bytearray(data) + bytes(16)
    struct.pack_into(">I", extended, 40, size+16)
    malformed(extended, "slice 2 .*__LINKEDIT is not the last")
    return jobs


def main():
    linkers = {name: [Path(os.environ[f"{name.upper()}_DIR"]) / "ld64.lld"] for name in ("lld", "bald")}
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        objects(work)
        images = links(work, linkers)
        universal_jobs = universal(work)
        with ThreadPoolExecutor() as pool:
            list(pool.map(compare, images))
            jobs = [job for image in images if re.match(r"(small|dylib)-(10.13|14.0)\.(arm64|x86_64)\.", image.name)
                    for job in damaged(work, image)]
            jobs += universal_jobs
            jobs += tries(work, work / "dylib-14.0.arm64.lld") + signed(work, work / "dylib.arm64e.bald")
            jobs += [job for arch in ARCHES for job in spare(work, work / f"incremental.{arch}.bald")]
            wrong = list(filter(None, pool.map(reject, jobs)))
        if wrong:
            sys.exit("\n".join(wrong))
        print(f"accepted {len(images)} images and rejected {len(jobs)} damaged ones")


if __name__ == "__main__":
    main()
