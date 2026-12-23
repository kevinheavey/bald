#!/usr/bin/env python3
"""Check MachoLinkRuntime on images from LLD and Bald, and on damaged ones.

Each accepted image must also agree with LLVM's tools, with hashlib and with
the unwind records of the objects it was linked from.
"""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ARCHES = ("arm64", "x86_64")
LINKERS = {name: Path(os.environ[name], "ld64.lld") for name in ("LLD_DIR", "BALD_DIR")}
CHECKER = Path(os.environ["LEAN_PATH"], "MachoLinkRuntimeMain")

SOURCES = {
    # Exceptions, cleanups, thread-locals of several kinds and alignments,
    # and frames with and without a frame pointer.
    "main.cc": r"""
extern "C" int puts(const char *);
extern "C" int odd(int), many0(int);
extern thread_local int imported;
struct T { int v; T(int); ~T(); };
thread_local int counter = 5;
thread_local int zero;
thread_local long big[4] = {1, 2, 3};
alignas(32) thread_local char aligned[40];
static thread_local T local(3);
[[gnu::noinline]] int thrower(int n) {
    T t(n);
    if (n > 3) throw n;
    return t.v + counter + zero + aligned[n] + imported;
}
int catcher(int n) {
    try { return thrower(n); } catch (int e) { return e + big[1]; } catch (...) { return -1; }
}
[[gnu::noinline]] int plain(int a, int b) { return a * b; }
int leaf(int a) { return a + 1; }
[[gnu::noinline]] int quiet(int n) noexcept { return thrower(n); }
void large(int *p) { char buf[9000]; p[0] = thrower((int)(long)buf); p[1] = plain(p[0], 3); }
int main(int c, char **) { large(&c); return catcher(c) + local.v + leaf(c) + quiet(c) + odd(c) + many0(c); }
T::T(int n) : v(n) { puts("ctor"); }
T::~T() { puts("dtor"); }
""",
    # Compact encodings cannot express these frames. Two differ only in their
    # unwind programs, so they must not be folded. One also catches.
    "odd.s": """
.text
.globl _odd, _other, _caught, _bare
.p2align 4
_odd:
 .cfi_startproc
 .cfi_def_cfa_offset 48
 .cfi_escape 0x2e, 0x10
 nop
 ret
 .cfi_endproc
.p2align 4
_other:
 .cfi_startproc
 .cfi_def_cfa_offset 80
 .cfi_escape 0x2e, 0x10
 nop
 ret
 .cfi_endproc
.p2align 4
_caught:
 .cfi_startproc
 .cfi_personality 155, ___gxx_personality_v0
 .cfi_lsda 16, Ltable
 .cfi_def_cfa_offset 64
 .cfi_escape 0x2e, 0x10
 nop
 ret
 .cfi_endproc
.p2align 4
_bare:
 nop
 ret
.section __TEXT,__gcc_except_tab
.p2align 2
Ltable: .byte 255, 255, 1, 0
.subsections_via_symbols
""",
    "library.cc": """
thread_local int imported = 7;
int library(int n) { if (n) throw n; return imported; }
""",
    # A name at the end of the code is a function without instructions.
    "stop.s": ".text\n.globl _stop\n_stop:\n.subsections_via_symbols\n",
}
# How to link each image, after the platform and the output's name.
IMAGES = {
    "program": ["main.o", "odd.o", "many.o", "libimported.dylib", "system.tbd"],
    "stripped": ["-dead_strip", "-x", "main.o", "odd.o", "many.o", "libimported.dylib", "system.tbd"],
    "chained": ["-fixup_chains", "main.o", "odd.o", "many.o", "libimported.dylib", "system.tbd"],
    "opcodes": ["-no_fixup_chains", "main.o", "odd.o", "many.o", "libimported.dylib", "system.tbd"],
    "folded": ["--icf=all", "main.o", "odd.o", "many.o", "libimported.dylib", "system.tbd"],
    "libsmall.dylib": ["-dylib", "main.o", "odd.o", "library.o", "small.o", "system.tbd"],
    "libstop.dylib": ["-dylib", "odd.o", "stop.o", "system.tbd"],
}
# Bald lays out links for later patches unless asked not to.
BALD_IMAGES = {"plain": ["--no-incremental", *IMAGES["program"]]}
SYSTEM = """--- !tapi-tbd
tbd-version: 4
targets: [ x86_64-macos, arm64-macos ]
install-name: '/usr/lib/libSystem.B.dylib'
exports:
  - targets: [ x86_64-macos, arm64-macos ]
    symbols: [ _puts, _bzero, __tlv_bootstrap, __tlv_atexit, dyld_stub_binder, ___cxa_throw,
               ___cxa_allocate_exception, ___cxa_begin_catch, ___cxa_end_catch, ___gxx_personality_v0,
               __Unwind_Resume, __ZTIi, __ZSt9terminatev, ___stack_chk_fail, ___stack_chk_guard, ___chkstk_darwin ]
...
"""

RUST = r"""
use std::{cell::RefCell, collections::HashMap};
thread_local! { static LOCAL: RefCell<Vec<String>> = RefCell::new(vec!["a".into()]); }
fn main() {
    let caught = std::panic::catch_unwind(|| std::env::args().map(|a| a.len()).collect::<Vec<_>>()[9]);
    let map = HashMap::from([("x", caught.is_err())]);
    std::thread::spawn(|| LOCAL.with(|l| l.borrow_mut().push("b".into()))).join().unwrap();
    println!("{map:?} {}", LOCAL.with(|l| l.borrow().len()));
}
"""
# Versions of one file for a series of patches. They add, change and remove
# handlers and thread-locals, and move code.
EDITS = [
    "int first(int x) { return x + 1; }",
    "thread_local int a = 4; int first(int x) { try { may(x); } catch (int e) { return e; } return a += x; }",
    "thread_local int a = 4; thread_local long b; int first(int x) { b += x; return a += x + 9; }\n"
    "int second(int x) { volatile char big[9000]; big[x] = 1; may(x); return big[2]; }",
    "thread_local long b; int first(int x) { return x + 1; }\nint third(int x) noexcept { b++; return may(x); }",
    "int first(int x) { return x + 2; }",
]


def many(arch):
    """Repeated encodings fill compressed pages, and distinct ones regular pages."""
    lines = [".text"]
    for i in range(5000):
        size = 16 * (i % 3 + 1 if i < 2500 else i % (2000 if arch == "arm64" else 120) + 1)
        lines += [f".globl _many{i}", ".p2align 2", f"_many{i}:", ".cfi_startproc", "nop",
                  f".cfi_def_cfa_offset {size}", "nop", ".cfi_endproc"]
    return "\n".join([*lines, ".subsections_via_symbols", ""])


def far_frames():
    """Frames past the 24-bit offset of a compact row, so that both linkers let functions share one."""
    frame = """.long 4f-3f
3: .long .-Lcommon
.set Lto_{0}, _{0}-.
.quad Lto_{0}
.quad 2
{1}
.byte 14, {2}
.p2align 3
4:
"""
    # The first frame has 16 MiB of augmentation data that nothing reads.
    long = ".uleb128 1 << 24\n.space 1 << 24"
    return "\n".join([
        ".text", *(f".globl _{name}\n_{name}: nop\nret" for name in ("long", "far", "farther")),
        ".section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support", ".p2align 3",
        'Lcommon: .long 2f-1f\n1: .long 0\n.byte 1\n.asciz "zR"\n.byte 1, 120, 16, 1, 16, 12, 7, 8, 144, 1\n.p2align 3\n2:',
        *(frame.format(*fields) for fields in (("long", long, 16), ("far", ".byte 0", 32), ("farther", ".byte 0", 48))),
        ".section __LD,__compact_unwind,regular,debug", ".p2align 3",
        *(f".quad _{name}\n.long 2, 0x4000000\n.quad 0, 0" for name in ("long", "far", "farther")),
        ".subsections_via_symbols", ""])


def run(*args, ok=True, env=None):
    result = subprocess.run([str(a) for a in args], text=True, capture_output=True, env={**os.environ, **(env or {})})
    if ok and result.returncode:
        raise SystemExit(f"{' '.join(map(str, args))}\n{result.stdout}{result.stderr}")
    return result


class Image:
    """The few header fields that the comparisons and the damage need."""

    def __init__(self, data):
        self.data = bytearray(data)
        self.sections, self.commands, self.segments = {}, {}, {}
        p = 32
        for _ in range(self.u32(16)):
            command, size = self.u32(p), self.u32(p + 4)
            self.commands[command] = p
            if command == 0x19:
                self.segments[self.name(p + 8)] = p
                for q in range(p + 72, p + 72 + 80 * self.u32(p + 64), 80):
                    address, length = struct.unpack_from("<QQ", data, q + 32)
                    self.sections[self.name(q)] = (address, length, self.u32(q + 48), q)
            p += size

    def u32(self, p):
        return struct.unpack_from("<I", self.data, p)[0]

    def u64(self, p):
        return struct.unpack_from("<Q", self.data, p)[0]

    def name(self, p):
        return bytes(self.data[p:p + 16]).rstrip(b"\0").decode()

    def at(self, address):
        for p in self.segments.values():
            start, _, offset, stored = struct.unpack_from("<4Q", self.data, p + 24)
            if start <= address < start + stored:
                return offset + address - start
        raise KeyError(hex(address))

    def blob(self, command):
        p = self.commands[command]
        return self.u32(p + 8), self.u32(p + 12)

    def directory(self):
        """File positions of the code directory and its first page hash, and the limit and page size."""
        start, _ = self.blob(0x1D)
        d = start + struct.unpack_from(">I", self.data, start + 16)[0]
        hashes, = struct.unpack_from(">I", self.data, d + 16)
        limit, = struct.unpack_from(">I", self.data, d + 32)
        return d, d + hashes, limit, 1 << self.data[d + 39]

    def pages(self):
        _, _, limit, page = self.directory()
        return [hashlib.sha256(self.data[i:min(limit, i + page)]).digest() for i in range(0, limit, page)]

    def sign(self):
        if 0x1D in self.commands:
            first = self.directory()[1]
            for i, digest in enumerate(self.pages()):
                self.data[first + 32 * i:first + 32 * i + 32] = digest
        return bytes(self.data)


def check(path, *options):
    result = run(CHECKER, path, *options, ok=False)
    if result.returncode:
        return None, result.stderr
    rows = [line.split(" ") for line in result.stdout.splitlines()]
    return {kind: [r[1:] for r in rows if r[0] == kind] for kind in
            ("unwind", "start", "thread", "template", "unsigned", "signature", "hash")}, result.stdout


def symbols(path):
    out = {}
    for line in run("llvm-nm", "--defined-only", path).stdout.splitlines():
        address, _, name = line.split(" ", 2)
        out.setdefault(name, int(address, 16))
    return out


def frames(path):
    """The range and unwind program of each frame, by address."""
    text = run("llvm-dwarfdump", "--eh-frame", path).stdout
    return {int(m[1], 16): (int(m[2], 16) - int(m[1], 16), re.findall(r"^  DW_CFA_(?!nop).*", m[3], re.M)) for m in
            re.finditer(r"FDE cie=\w+ pc=(\w+)\.\.\.(\w+)\n(.*?)(?=^[0-9a-f]{8} |\Z)", text, re.M | re.S)}


def dwarf(arch):
    return 4 if arch == "x86_64" else 3


def compare_tools(path, report):
    """LLVM reads the same tables, and hashlib gives the same hashes."""
    image = Image(path.read_bytes())
    base = image.u64(image.segments["__TEXT"] + 24)
    printed = run("llvm-objdump", "--macho", "--unwind-info", path).stdout
    wanted = [(base + int(a, 16), int(e, 16)) for a, e in
              re.findall(r"\]: function offset=(0x\w+), encoding(?:\[\d+\])?=(0x\w+)", printed)]
    assert wanted == [(int(r[0]), int(r[2])) for r in report["unwind"]], f"{path}: unwind rows differ from LLVM's"
    printed = run("llvm-objdump", "--macho", "--function-starts", path).stdout.splitlines()[1:]
    assert [int(a, 16) for a in printed if a] == [int(r[0]) for r in report["start"]], f"{path}: function starts differ"
    if 0x1D in image.commands:
        assert [r[0] for r in report["hash"]] == [d.hex() for d in image.pages()], f"{path}: page hashes differ"
    # Kinds of page: 2 is regular and 3 is compressed.
    _, _, start, _ = image.sections["__unwind_info"]
    top, count = image.u32(start + 20), image.u32(start + 24)
    return {image.u32(start + image.u32(start + top + 12 * i + 4)) for i in range(count - 1)}


def compare_objects(path, objects, report, arch):
    """Each function keeps the frame, handler and exception table of its object."""
    names, rows = symbols(path), {int(r[0]): r for r in report["unwind"]}
    image, seen, programs = Image(path.read_bytes()), 0, frames(path)
    for file in objects:
        data = Image(file.read_bytes())
        own = {}
        for name, address in symbols(file).items():
            if name.startswith("_") and name in names:
                own.setdefault(address, name)
        entries = re.split(r"  Entry at offset .*", run("llvm-objdump", "--macho", "--unwind-info", file).stdout)[1:]
        wanted = frames(file)
        for entry in entries:
            start = int(re.search(r"start: +(0x\w+)", entry)[1], 16)
            if start not in own:
                continue
            encoding = int(re.search(r"compact encoding: +(0x\w+)", entry)[1], 16)
            personality, table = "personality function" in entry, re.search(r"LSDA: +(0x\w+)", entry)
            where = f"{path}: {own[start]}"
            address = names[own[start]]
            # Neighbours with the same encoding can share a row.
            key = address if address in rows else max(a for a in rows if a <= address)
            _, stop, found, handler, exceptions, _ = rows[key]
            assert address < int(stop), f"{where} is outside its row"
            assert key == address or not (personality or table), f"{where} lost its row"
            mask = 0x0F000000 if encoding >> 24 & 15 == dwarf(arch) else 0x0FFFFFFF
            assert int(found) & mask == encoding & mask, f"{where}: {int(found):#x} instead of {encoding:#x}"
            # LLVM does not relocate the paired fields of arm64 objects.
            if encoding >> 24 & 15 == dwarf(arch) and arch == "x86_64":
                assert programs[address] == wanted[start], f"{where}: another unwind program"
            if own[start] == "_caught":
                # The compact record leaves these to the frame.
                at = image.at(int(exceptions))
                assert handler != "-" and image.data[at:at + 4] == b"\xff\xff\1\0", f"{where} lost its handler"
                seen += 1
                continue
            assert (handler != "-") == personality and (exceptions != "-") == bool(table), f"{where} lost its handler"
            if table:
                # The header and call sites come first. None of them move.
                a = int(table[1], 16)
                section, size, offset, _ = data.sections["__gcc_except_tab"]
                n = min(12, section + size - a)
                at = image.at(int(exceptions))
                assert image.data[at:at + n] == data.data[offset + a - section:][:n], f"{where}: another exception table"
            seen += 1
    return seen


def damages(image):
    """Changes that each break one table, and the start of the complaint."""
    text, (_, size, info, _) = image.sections["__text"], image.sections["__unwind_info"]
    frames = image.sections["__eh_frame"]
    variables = image.sections["__thread_vars"]
    template = image.sections["__thread_data"]
    top, count = info + image.u32(info + 20), image.u32(info + 24)
    lsda = info + image.u32(top + 8)
    people = info + image.u32(info + 12)
    starts, _ = image.blob(0x26)

    def put(p, value, n=4):
        return lambda d: d.__setitem__(slice(p, p + n), (value % 256**n).to_bytes(n, "little"))

    def add(p, value, n=4):
        return put(p, int.from_bytes(image.data[p:p + n], "little") + value, n)

    fde = frames[2]
    while image.u32(fde + 4) == 0:
        fde += 4 + image.u32(fde)
    return [
        ("version", put(info, 2), "unsupported __unwind_info version"),
        ("array size", put(info + 24, size), "arrays outside __unwind_info"),
        ("page position", put(top + 4, size - 4), "__unwind_info page 0"),
        ("page kind", put(info + image.u32(top + 4), 4), "__unwind_info page 0"),
        ("page start", add(top, 4), "__unwind_info"),
        ("last page's end", put(top + 12 * (count - 1), 0), "__unwind_info page"),
        ("table's function", add(lsda, 4), "a row of __unwind_info names a missing"),
        ("personality slot", add(people, 0x100000), "the unwind row at"),
        ("frame's function", add(fde + 8, 4, 8), "in __eh_frame"),
        ("frame's end", put(fde + 16, 0, 8), "invalid code range"),
        ("frame's CIE", add(fde + 4, 4), "FDE without a CIE"),
        ("record length", put(frames[2], 0xFFFFFF), "invalid __eh_frame record"),
        ("early terminator", put(fde, 0), "records after the end of __eh_frame"),
        ("function start", add(starts, 1, 1), "function start"),
        ("no function starts", put(starts, 0, 1), "data after the function starts"),
        ("variable's key", put(variables[2] + 8, 1, 8), "the thread-local descriptor at"),
        ("variable's offset", put(variables[2] + 16, 1 << 20, 8), "the thread-local variable at"),
        ("template alignment", put(template[3] + 52, 12), "__DATA,__thread_data: misaligned"),
        ("descriptor flag", put(24, image.u32(24) & ~0x800000), "thread-local variables without"),
        ("code attribute", put(text[3] + 64, 0), "the unwind row at"),
    ]


def signature_damages(image):
    """Changes made after signing. The kernel would kill the program."""
    d, hashes, limit, page = image.directory()
    out = [(f"page {i // page}", i, f"wrong hash for page {i // page}") for i in range(page // 2, limit, page)]
    # The first page holds the load commands, so choose a byte of __TEXT's padding or code.
    out[0] = ("page 0", image.sections["__text"][2] - 1, "wrong hash for page 0")
    out += [(f"hash {i}", hashes + 32 * i + 31, f"wrong hash for page {i}") for i in range((limit + page - 1) // page)]
    out += [("magic", d + 3, "invalid code directory"), ("count", d + 31, "wrong number of page hashes"), ("limit", d + 35, "signature does not cover"),
            ("hash type", d + 37, "page hashes are not SHA-256"), ("page size", d + 39, "unsupported page size"),
            ("executable segment", d + 79, "signature describes another"), ("main flag", d + 87, "signature disagrees")]
    return out


def main():
    for name in ("llvm-objdump", "llvm-nm", "clang", "clang++"):
        run(name, "--version")
    pool = ThreadPoolExecutor(os.cpu_count())
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)

        def hashed(n):
            data = hashlib.shake_128(bytes([n])).digest(n)
            file = tmp / f"message{n}"
            file.write_bytes(data)
            assert run(CHECKER, "--sha256", file).stdout.strip() == hashlib.sha256(data).hexdigest(), f"SHA-256 of {n} bytes"
        list(pool.map(hashed, [0, 1, 3, 54, 55, 56, 57, 63, 64, 65, 118, 119, 120, 121, 127, 128, 129, 200]))

        def compile_(arch, name, text, dir_=None):
            dir_ = dir_ or tmp / arch
            source = dir_ / name
            source.write_text(text)
            run("clang++" if name.endswith(".cc") else "clang", "-target", f"{arch}-apple-macos12", "-c", source,
                "-o", source.with_suffix(".o"), *(["-O1", "-std=c++17"] if name.endswith(".cc") else []))
        jobs = []
        for arch in ARCHES:
            (tmp / arch).mkdir()
            (tmp / arch / "system.tbd").write_text(SYSTEM)
            small = ".globl _many0\n_many0:\n ret\n.subsections_via_symbols\n"
            jobs += [(arch, *item) for item in {**SOURCES, "many.s": many(arch), "small.s": small}.items()]
        jobs.append(("x86_64", "far.s", far_frames()))
        list(pool.map(lambda j: compile_(*j), jobs))

        def link(linker, arch, name, args):
            dir_ = tmp / arch
            out = dir_ / linker
            out.mkdir(exist_ok=True)
            inputs = [out / a if a == "libimported.dylib" else dir_ / a if a.endswith((".o", ".tbd")) else a for a in args]
            run(LINKERS[linker], "-arch", arch, "-platform_version", "macos", "12", "12", "-o", out / name, *inputs)
            return out / name

        def verify(path, arch, inputs):
            """Check an image and compare it. Return how many functions were compared, and the kinds of page."""
            report, text = check(path, *(["--signed"] if arch == "arm64" else []))
            assert report, text
            kinds = compare_tools(path, report)
            return compare_objects(path, [a for a in inputs if a.suffix == ".o"], report, arch), kinds

        def test(job):
            linker, arch, name, args = job
            path = link(linker, arch, name, args)
            seen, kinds = verify(path, arch, [tmp / arch / a for a in args if a.endswith(".o")])
            assert seen > {"stripped": 0, "libstop.dylib": 2}.get(name, 5), f"{path}: compared {seen} functions"
            if name == ("program" if linker == "LLD_DIR" else "plain"):
                assert 3 in kinds and (2 in kinds or arch == "x86_64"), f"{path}: page kinds {kinds}"
            return path, arch

        def rust(job):
            """The standard library brings real objects, with thousands of functions."""
            linker, arch = job
            dir_ = tmp / arch / linker
            for name in "System", "c", "m":
                (dir_ / f"lib{name}.tbd").write_text(SYSTEM.replace("libSystem.B", f"lib{name}"))
            (dir_ / "main.rs").write_text(RUST)
            target = f"{arch.replace('arm64', 'aarch64')}-apple-darwin"
            run("rustc", "--target", target, "-O", dir_ / "main.rs", "-o", dir_ / "rust", "-L", dir_, "-C",
                f"linker={LINKERS[linker]}", "-C", "linker-flavor=ld64.lld", "-C", "link-args=-undefined dynamic_lookup",
                env={"SDKROOT": "/"})
            verify(dir_ / "rust", arch, [])
            return dir_ / "rust", arch

        def edit(arch):
            """Bald patches its last output. Every patched image must still pass."""
            dir_ = tmp / arch / "edits"
            dir_.mkdir()
            head = "struct T { int v; T(int); ~T(); }; int may(int);\n"
            # An edit must not add the first use of a section or an import.
            sources = {"rest.cc": """
                T::T(int n) : v(n) {}
                T::~T() { may(v); }
                thread_local int c = 1;
                thread_local long d;
                int may(int n) { if (n > 9) throw n; return n; }
                int guarded(int n) noexcept { T t(n); return may(n); }
                int main(int n, char **) { try { return may(n) + c++; } catch (int e) { return e + d++; } }
                """, "edited.cc": ""}
            patched = 0
            for step, text in enumerate(EDITS):
                sources["edited.cc"] = text
                for name, source in sources.items():
                    compile_(arch, name, head + source, dir_)
                inputs = [dir_ / "edited.o", dir_ / "rest.o"]
                log = run(LINKERS["BALD_DIR"], "--no-fork", "--stats", "--incremental", f"--cache={dir_}/cache", "-arch",
                          arch, "-platform_version", "macos", "12", "12", "-o", dir_ / "out", *inputs,
                          tmp / arch / "system.tbd", env={"BALD_INTERNAL_REPLACE_SPACING": "0"}).stderr
                patched += "patch-link:" in log
                assert verify(dir_ / "out", arch, inputs)[0] > 1, f"edit {step}: too few functions"
            assert patched > 1, f"{arch}: only {patched} patches"
            return dir_ / "out", arch

        def far(linker):
            path = link(linker, "x86_64", "far.dylib", ["-dylib", "far.o"])
            report, text = check(path)
            assert report, text
            rows = [int(row[0]) for row in report["unwind"]]
            assert rows == [a + b for a in rows[:1] for b in (0, 2, 4)], f"{path}: {rows}"
            entries = re.findall(r"function offset=(0x\w+)", run("llvm-objdump", "--macho", "--unwind-info", path).stdout)
            assert len(set(entries)) < 5, f"{path}: the far functions do not share a row"

        def frames_only(job):
            """Without __unwind_info, the unwinder reads all of __eh_frame."""
            path, arch = job
            image = Image(path.read_bytes())
            q = image.sections["__unwind_info"][3]
            image.data[q:q + 16] = b"__unwind_gone".ljust(16, b"\0")
            file = path.with_name("frames-only")
            file.write_bytes(image.sign())
            report, text = check(file)
            assert report, text
            rows = {int(r[0]): int(r[1]) - int(r[0]) for r in report["unwind"]}
            assert rows == {a: n for a, (n, _) in frames(path).items()} and len(rows) > 1, f"{path}: {rows}"
        libraries = [(k, a, "libimported.dylib", ["-dylib", "library.o", "system.tbd"]) for k in LINKERS for a in ARCHES]
        list(pool.map(lambda j: link(*j), libraries))
        jobs = [(k, a, n, args) for k in LINKERS for a in ARCHES for n, args in
                [*IMAGES.items(), *(BALD_IMAGES.items() if k == "BALD_DIR" else [])]]
        rusts = [pool.submit(rust, (k, a)) for k in LINKERS for a in ARCHES]
        edits = [pool.submit(edit, a) for a in ARCHES]
        images = list(pool.map(test, jobs))
        small = [i for i in images if i[0].name == "libsmall.dylib"]
        list(pool.map(frames_only, small))
        list(pool.map(far, LINKERS))
        images += [f.result() for f in rusts + edits]

        def reject(job):
            path, name, data, reason = job
            file = path.parent / f"damaged-{path.name}-{name}".replace(" ", "-").replace("'", "")
            file.write_bytes(data)
            report, text = check(file)
            file.unlink()
            assert not report, f"{path}: accepted a wrong {name}"
            assert reason in text, f"{path}: {name}: {text}"
        jobs = []
        for path, arch in small:
            image = Image(path.read_bytes())
            for name, change, reason in damages(image):
                broken = Image(image.data)
                change(broken.data)
                jobs.append((path, name, broken.sign(), reason))
            if arch == "arm64":
                for name, p, reason in signature_damages(image):
                    broken = bytearray(image.data)
                    broken[p] ^= 1
                    jobs.append((path, name, bytes(broken), reason))
                jobs.append((path, "appended byte", bytes(image.data) + b"\0", "data after the signature"))
        list(pool.map(reject, jobs))
    print(f"accepted {len(images)} images and rejected {len(jobs)} damaged ones")


if __name__ == "__main__":
    main()
