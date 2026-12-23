#!/usr/bin/env python3
"""Compare the Lean readers for Mach-O with LLVM's tools.

Objects come from Clang, its assembler, Rust and `ld64 -r`, libraries from LLD,
Bald and text stubs written here. Damaged files must be refused without a crash.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

LINKERS = {"lld": Path(os.environ["LLD_DIR"]) / "ld64.lld", "bald": Path(os.environ["BALD_DIR"]) / "ld64.lld"}
READER = Path(os.environ["LEAN_PATH"]) / "MachoLinkReadMain"
CLANG = os.environ.get("CLANG", "clang")
TARGETS = {"arm64": "arm64-apple-macos11", "x86_64": "x86_64-apple-macos10.15"}

SOURCES = {
    "base.c": r"""
extern int far(const char *, ...);
extern int maybe(void) __attribute__((weak_import));
static int hidden_state; int shared = 3; int zero[1000]; _Thread_local int each = 7; _Thread_local long blank;
__attribute__((visibility("hidden"))) const char *const words[] = {"one", "two", "one"};
__attribute__((constructor)) static void begin(void) { hidden_state++; }
__attribute__((weak)) int replaced(void) { return 1; }
__attribute__((aligned(64))) char block[64] = {1};
double scale(double x) { return x * 2.5 + 0.125; }
int pick(int n) {
  switch (n) { case 0: return far("a"); case 1: return shared; case 2: return each; case 3: return zero[n];
    case 4: return replaced(); case 5: return maybe ? maybe() : 9; case 6: return far("b%s", words[n - 4]); }
  return (int)blank + hidden_state;
}
""",
    "throw.cc": r"""
struct Base { virtual ~Base(); virtual int f() const { return 1; } };
struct Left : virtual Base { int f() const override; };
struct Trace { ~Trace(); };
int Left::f() const { return 2; }
template <class T> T twice(T x) { static T kept = x; return kept * 2; }
inline int counter() { static int n = twice(4); return ++n; }
int run(Base *b) {
  Trace t;
  try { if (counter() > 3) throw b->f(); return dynamic_cast<Left *>(b) != nullptr; }
  catch (int n) { return n; } catch (...) { throw; }
}
Left made;
""",
    "list.m": r"""
typedef struct objc_class *Class;
__attribute__((objc_root_class)) @interface Root { Class isa; int count; } + (id)alloc; - (int)count; @end
@interface NSString : Root @end
@interface NSConstantString : NSString @end
extern Class __CFConstantStringClassReference;
@protocol Named - (id)name; @end
@interface Item : Root <Named> { int value; } @property int value; @end
@implementation Item @synthesize value; - (id)name { return (id)@"item"; } @end
@interface Item (More) - (int)more; @end
@implementation Item (More) - (int)more { return [self count] + self.value; } @end
id make(void) { return [Item alloc]; }
""",
}

ASSEMBLY = r"""
.subsections_via_symbols
.build_version macos, 11, 0 sdk_version 12, 3
.linker_option "-lfoo"
.linker_option "-framework", "Bar"
.text
_a: nop
 nop
_b:
.data_region jt32
 .long 0
.end_data_region
_c: nop
.data
.quad 7
_d: .quad _far+16
.quad _shown-_d+8
.quad _d-_shown
.long _shown-_d
.long 0
.alt_entry _inner
_inner: .quad 1
.globl _shown
.private_extern _shown
_shown: .quad 0
.no_dead_strip _shown
_end:
.comm _common,24,3
.comm _plain,24
.weak_reference _wanted
.quad _wanted
.globl _alias
_alias = _far
.globl _fixed
_fixed = 0x1234
.section __DATA,__nl_symbol_ptr,non_lazy_symbol_pointers
.indirect_symbol _far
.quad 0
.indirect_symbol _near
.quad 0
.zerofill __DATA,__bss,_room,64,4
.tbss _thread$tlv$init,8,3
.cstring
.asciz "one"
.asciz ""
.asciz "two"
.literal8
.quad 5
.quad 6
"""
MACHINE = {
    "arm64": r"""
.text
_f: adrp x0, _far@PAGE+4
 add x0, x0, _far@PAGEOFF+4
 adrp x1, _far@GOTPAGE
 ldr x1, [x1, _far@GOTPAGEOFF]
 adrp x2, _t@TLVPPAGE
 ldr x2, [x2, _t@TLVPPAGEOFF]
 bl _far
""",
    "x86_64": r"""
.text
_f: movq _far@GOTPCREL(%rip), %rax
 cmpq $0, _far@GOTPCREL(%rip)
 movq _t@TLVP(%rip), %rdi
 movl $5, _far+4(%rip)
 movw $5, _far(%rip)
 movb $5, _far(%rip)
 leaq L_text(%rip), %rax
 callq _far
.cstring
L_text: .asciz "three"
""",
}


def tool(name):
    # Some distributions keep these beside Clang and not in PATH.
    found = shutil.which(name) or shutil.which(run(CLANG, f"--print-prog-name={name}").decode().strip())
    if not found:
        sys.exit(f"missing {name}")
    return found


def run(*args, **kwargs):
    result = subprocess.run([str(a) for a in args], capture_output=True, **kwargs)
    if result.returncode:
        sys.exit(f"{' '.join(map(str, args))}\n{result.stderr.decode(errors='replace')}")
    return result.stdout


def text(data):
    """Names are bytes. The reader and this script give each byte a character."""
    return data.decode("latin1")


def read(arch, paths, platform=1):
    """What the reader says about each file, as rows of fields."""
    result = subprocess.run([READER, arch, str(platform), *paths], capture_output=True)
    if result.returncode or result.stderr:
        sys.exit(f"reader failed: {result.stderr[:2000].decode(errors='replace')}")
    files = {}
    # A library can be followed by others from the same file.
    for row in result.stdout.decode().split("\n")[:-1]:
        row = row.split("\t")
        if row[0] in ("object", "library", "archive", "error"):
            files.setdefault(row[1], []).append([])
            current = files[row[1]][-1]
        current.append(row)
    assert list(files) == [str(p) for p in paths]
    return files


def same(what, found, expected):
    if found != expected:
        extra = [x for x in found if x not in expected][:5]
        missing = [x for x in expected if x not in found][:5]
        sys.exit(f"{what}\n reader: {extra or found[:5]}\n LLVM:   {missing or expected[:5]}")


def value(block, key):
    found = re.search(rf"^ *{key}: (.*)$", block, re.MULTILINE)
    return found[1] if found else ""


def number(block, key):
    found = re.search(rf"^ *{key}\b.*?\((0x[0-9A-Fa-f]+|\d+)\)$", block, re.MULTILINE)
    return int(found[1] if found else value(block, key), 0)


def expected_object(path):
    """Read llvm-readobj's report into the rows that the reader prints."""
    report = text(run(tool("llvm-readobj"), "-h", "-S", "-r", "--expand-relocs", "-s", "--macho-data-in-code",
                      "--macho-linker-options", "--macho-version-min", path))
    contents = path.read_bytes()
    arm = value(report, "Arch") == "aarch64"
    rows = [["object", str(path), "arm64" if arm else "x86_64",
             "true" if "MH_SUBSECTIONS_VIA_SYMBOLS" in report else "false"]]
    names = []
    symbols = []
    stabs = set()
    for block in re.findall(r"^  Symbol \{\n(.*?)^  \}$", report, re.MULTILINE | re.DOTALL):
        name = re.search(r"^    Name: (.*) \((\d+)\)$", block, re.MULTILINE)
        kind = re.search(r"^    Type: .*\((0x\w+)\)$", block, re.MULTILINE)
        if not kind:
            stabs.add(name[2])
            continue
        names.append((name[1], name[2]))
        symbols.append((name[1], int(kind[1], 16), number(block, "Section"), number(block, "Flags"),
                        int(value(block, "Value"), 0), "\n    Extern\n" in "\n" + block, "PrivateExtern" in block))
    sections = re.findall(r"^  Section \{\n(.*?)^  \}$", report.split("\nRelocations [")[0], re.MULTILINE | re.DOTALL)
    # Relocations are grouped under `Section NAME {`, without those that have none.
    groups = [re.findall(r"Relocation \{\n(.*?)\n    \}", g, re.DOTALL) for g in
              re.findall(r"^  Section \S* ?\{\n(.*?)^  \}$",
                         report.split("\nRelocations [")[1].split("\nSymbols [")[0], re.MULTILINE | re.DOTALL)]
    where = []
    for block in sections:
        name, segment = (re.search(rf"^    {k}: (.*) \(", block, re.MULTILINE)[1] for k in ("Name", "Segment"))
        kind, size, start = number(block, "Type"), int(value(block, "Size"), 0), number(block, "Offset")
        stored = kind not in (1, 0xc, 0x12)
        data = contents[start:start + size] if stored else b""
        assert not stored or len(data) == size
        address = int(value(block, "Address"), 0)
        where.append((segment, name, kind, address, size, data))
        rows.append(["section", segment, name, str(number(block, "Attributes") << 8 | kind),
                     str(1 << number(block, "Alignment")), str(address), str(size), str(zlib.crc32(data)),
                     str(int(value(block, "Reserved1"), 0)), str(int(value(block, "Reserved2"), 0))])
        minus, addend, count = "", 0, int(value(block, "RelocationCount"))
        for r in groups.pop(0) if count else []:
            count -= 1
            code = number(r, "Type")
            target = re.search(r"^ *(Symbol|Section): (.*) \((\d+)\)$", r, re.MULTILINE)
            if arm and code == 10:
                # Addends are signed and have 24 bits.
                addend = (int(target[3]) + 2**23) % 2**24 - 2**23
                continue
            target = f"symbol {target[2]}" if target[1] == "Symbol" else f"section {int(target[3]) - 1}"
            if code == (1 if arm else 5):
                minus = target
                continue
            rows.append(["fixup", str(int(value(r, "Offset"), 0)), str(code), str(1 << int(value(r, "Length"))),
                         "true" if value(r, "PCRel") == "1" else "false", target, minus, str(addend)])
            minus, addend = "", 0
        assert count == 0
        if kind == 6:
            # The assembly has one symbol from elsewhere, then one from this table.
            rows += [["fixup", str(8 * i), "0", "8", "false", f"symbol {n}", "", "0"]
                     for i, n in enumerate(("_far", "_near"))]
    for name, kind, section, desc, at, external, hidden in symbols:
        place = {0: "undefined", 2: "absolute", 0xa: "alias _far", 0xe: f"section {section - 1}"}[kind]
        if kind == 0 and at:
            power = desc >> 8 & 15
            place = f"common {at} {1 << power if power else 0}"
        rows.append(["symbol", name, place, str(at), str(external).lower(), str(hidden).lower(), str(desc)])
    for entry in re.findall(r"Entry \{\n(.*?)\}", report, re.DOTALL):
        rows.append(["data", *(value(entry, k) for k in ("Offset", "Length", "Kind"))])
    for block in re.findall(r"^Linker Options \{\n(.*?)^\}", report, re.MULTILINE | re.DOTALL):
        rows.append(["option", *re.findall(r"^ *Value: (.*)$", block, re.MULTILINE)])
    minimum, sdk = value(report, "Version"), value(report, "SDK")
    if minimum:
        rows.append(["platform", "1", packed(minimum), "0" if sdk == "n/a" else packed(sdk)])
    return rows, where, symbols


def packed(version):
    major, minor, patch = ([int(x) for x in version.split(".")] + [0, 0])[:3]
    return str(major << 16 | minor << 8 | patch)


def cuts(section, index, symbols, divided):
    """Where a section's atoms start, worked out without the reader."""
    segment, name, kind, address, size, data = section
    if kind == 2:
        found = [m.end() for m in re.finditer(b"\0", data)]
    elif kind in (3, 4, 5, 14) or (segment, name) in (("__DATA", "__cfstring"), ("__LD", "__compact_unwind")):
        found = range(0, size, {3: 4, 4: 8, 5: 8, 14: 16}.get(kind, 32))
    elif (segment, name) == ("__TEXT", "__eh_frame"):
        found, p = [], 0
        while p < size:
            found.append(p)
            length = struct.unpack_from("<I", data, p)[0]
            if length == 0:
                break
            p += 4 + length
    elif divided:
        found = [at - address for _, k, s, desc, at, *_ in symbols if k == 14 and s == index + 1 and not desc & 0x200]
    else:
        found = []
    return sorted({0} | {c for c in found if 0 < c < size})


def compare_object(path, rows):
    expected, sections, symbols = expected_object(path)
    names = [s[0] for s in symbols]

    def named(target):
        kind, _, n = target.partition(" ")
        return f"symbol {names[int(n)]}" if kind == "symbol" else target
    parts = [r for r in rows if r[0] in ("atom", "part")]
    rows = [r[:5] + [named(r[5]), named(r[6]), r[7]] if r[0] == "fixup" else r for r in rows]
    order = ["object", "section", "symbol", "data", "option", "platform"]
    for kind in order:
        kinds = (kind, "fixup") if kind == "section" else (kind,)
        same(f"{path}: {kind}", [r for r in rows if r[0] in kinds], [r for r in expected if r[0] in kinds])
    atoms = [[int(x) for x in r[1:]] for r in parts if r[0] == "atom"]
    for i, section in enumerate(sections):
        same(f"{path}: atoms of {section[1]}", [a[1] for a in atoms if a[0] == i],
             cuts(section, i, symbols, expected[0][3] == "true"))
    # Each symbol is in the last atom that starts at or before it.
    inside = sorted((s, i) for i, (_, k, s, *_) in enumerate(symbols) if k == 14)
    same(f"{path}: named atoms", sorted((a[0] + 1, i) for a in atoms for i in a[3:]), inside)
    for section, start, size, *found in atoms:
        for i in found:
            at = symbols[i][4] - sections[section][3]
            assert start <= at < start + size or at == start + size == sections[section][4], (path, names[i])
    fields, start, section = [], 0, 0
    for r in parts:
        if r[0] == "atom":
            section, start = int(r[1]), int(r[2])
        else:
            fields.append((section, start + int(r[1]), *r[2:5]))
    whole, section = [], -1
    for r in rows:
        section += r[0] == "section"
        if r[0] == "fixup":
            whole.append((section, int(r[1]), *r[2:5]))
    same(f"{path}: fields of atoms", sorted(fields), sorted(whole))
    return len(symbols)


def objects(work, pool):
    """Compile everything, and take the objects out of Rust's libraries."""
    made = {arch: [] for arch in TARGETS}
    jobs = []
    for arch, target in TARGETS.items():
        for name, source in SOURCES.items():
            (work / name).write_text(source)
            for level in ("-O0", "-O2"):
                out = work / f"{name}{level}.{arch}.o"
                extra = ["-g"] if level == "-O0" else ["-fno-asynchronous-unwind-tables"] if name == "base.c" else []
                jobs.append(pool.submit(run, CLANG, f"--target={target}", level, *extra, "-c", work / name, "-o", out))
                made[arch].append(out)
        source, out = work / f"edge.{arch}.s", work / f"edge.{arch}.o"
        source.write_text(ASSEMBLY + MACHINE[arch])
        jobs.append(pool.submit(run, CLANG, f"--target={target}", "-c", source, "-o", out))
        made[arch].append(out)
        rust = {"arm64": "aarch64", "x86_64": "x86_64"}[arch] + "-apple-darwin"
        libraries = Path(run("rustc", "--print", "target-libdir", "--target", rust, cwd=Path(__file__).parent)
                         .decode().strip())
        rlibs = sorted(libraries.glob("*.rlib"))
        if not rlibs:
            sys.exit(f"no Rust libraries for {rust}: run `rustup target add {rust}`")
        for rlib in rlibs:
            directory = work / arch / rlib.stem
            directory.mkdir(parents=True)
            run(tool("llvm-ar"), "x", rlib, cwd=directory)
            made[arch] += sorted(directory.glob("*.o"))
        # rustc names its temporary files after the crate and puts them beside
        # the output, so two targets in one directory delete each other's.
        out = work / arch / "program.o"
        (work / "program.rs").write_text(
            'use std::collections::HashMap;\nthread_local!(static N: std::cell::Cell<u32> = const { std::cell::Cell::new(3) });\n'
            'pub fn run(x: &[String]) -> HashMap<String, u32> { N.with(|n| x.iter().map(|s| (s.clone(), n.get())).collect()) }\n')
        jobs.append(pool.submit(run, "rustc", "--crate-type=lib", "--emit=obj", "-O", "-Cpanic=unwind", "--target", rust,
                                work / "program.rs", "-o", out, cwd=Path(__file__).parent))
        made[arch].append(out)
    for job in jobs:
        job.result()
    return made


def check_objects(made, pool):
    def compare(arch, paths):
        return sum(compare_object(p, rows[0]) for p, rows in
                   zip(paths, read(arch, paths).values()))
    jobs = []
    for arch, paths in made.items():
        # Compare in groups, so that a large file does not hold up the rest.
        jobs += [pool.submit(compare, arch, paths[i::8]) for i in range(8) if paths[i::8]]
    count = sum(j.result() for j in jobs)
    print(f"read {sum(map(len, made.values()))} objects with {count} symbols as LLVM does")


def expected_exports(path, arch):
    """Names in a dylib's export trie. The fields hold no spaces."""
    report = text(run(tool("llvm-objdump"), "--macho", f"--arch={arch}", "--exports-trie", path))
    rows = []
    for row in report.split("Exports trie:\n")[1].splitlines():
        found = re.match(r"(?:0x\w+|\[re-export\])\s+(\S+)(.*)", row)
        rows.append(["export", found[1], str("weak_def" in found[2]).lower(), str("per-thread" in found[2]).lower()])
    return sorted(rows)


def check_dylibs(work, made, maker, pool):
    linker = LINKERS[maker]
    work = work / maker
    work.mkdir()
    stub = work / "system.tbd"
    names = ["dyld_stub_binder", "_far", "_maybe", "__tlv_bootstrap"]
    stub.write_text("--- !tapi-tbd\ntbd-version: 4\ntargets: [ x86_64-macos, arm64-macos ]\n"
                    "install-name: /usr/lib/libSystem.B.dylib\nexports:\n"
                    f"  - targets: [ x86_64-macos, arm64-macos ]\n    symbols: [ {', '.join(names)} ]\n...\n")

    def link(arch, out, *args, version="11"):
        run(linker, "-arch", arch, "-platform_version", "macos", version, "12.1", "-dylib", "-undefined",
            "dynamic_lookup", "-o", out, *args, stub)
        return out
    count = 0
    images = {}
    for arch in TARGETS:
        inner = link(arch, work / f"inner.{arch}.dylib", made[arch][0], "-install_name", "@rpath/libinner.dylib")
        images[arch] = []
        for version in ("10.13", "11", "13"):
            if arch == "arm64" and version == "10.13":
                continue
            out = link(arch, work / f"outer.{version}.{arch}.dylib", work.parent / f"throw.cc-O2.{arch}.o",
                       "-install_name", "/usr/lib/libouter.dylib", "-current_version", "3.4.5", "-compatibility_version",
                       "2", "-reexport_library", inner, "-rpath", "@loader_path/../lib", "-rpath", "/opt",
                       "-umbrella", "Whole", "-mark_dead_strippable_dylib", version=version)
            images[arch].append(out)
        images[arch].append(inner)
        found = read(arch, images[arch])
        for path in images[arch]:
            [rows] = found[str(path)]
            same(f"{path}: exports", sorted(r for r in rows if r[0] == "export"), expected_exports(path, arch))
            count += sum(r[0] == "export" for r in rows)
            if path != inner:
                assert rows[0][2:] == ["/usr/lib/libouter.dylib", packed("3.4.5"), packed("2"), "true", "Whole"], rows[0]
                same(f"{path}: paths", [r for r in rows if r[0] in ("reexport", "runpath")],
                     [["reexport", "@rpath/libinner.dylib"], ["runpath", "@loader_path/../lib"], ["runpath", "/opt"]])
                assert ["platform", "1", packed(path.name.split(".")[1] + (".13" if "10.13" in path.name else "")),
                        packed("12.1")] in rows, rows[1]
        # Without the command for its trie, the same names come from the symbol table.
        data = bytearray(inner.read_bytes())
        for at, code in commands(data):
            if code in (0x80000022, 0x80000033):
                struct.pack_into("<I", data, at, 0x26)
        old = work / f"old.{arch}.dylib"
        old.write_bytes(data)
        [rows] = read(arch, [old])[str(old)]
        same(f"{old}: exports", sorted(r for r in rows if r[0] == "export"), expected_exports(inner, arch))
    for flags in ([], ["-fat64"]):
        fat = work / f"fat{len(flags)}.dylib"
        run(tool("llvm-lipo"), "-create", *flags, *(images[a][-1] for a in TARGETS), "-output", fat)
        for arch in TARGETS:
            whole, slice_ = (read(arch, [p])[str(p)] for p in (fat, images[arch][-1]))
            same(f"{fat}: {arch}", whole[0][1:], slice_[0][1:])
    print(f"read {sum(map(len, images.values()))} dylibs from {maker} with {count} exports as LLVM does")


def check_partial(work, made):
    """Bald's own objects, from `-r`, must be as readable as a compiler's."""
    outputs = []
    for arch in TARGETS:
        out = work / f"partial.{arch}.o"
        run(LINKERS["bald"], "-arch", arch, "-platform_version", "macos", "11", "12.1", "-r", "-o", out,
            *(work / f"{name}-O2.{arch}.o" for name in ("base.c", "throw.cc")))
        for rows in read(arch, [out])[str(out)]:
            compare_object(out, rows)
        outputs.append(out)
    print(f"read {len(outputs)} objects from bald -r as LLVM does")
    return outputs


def commands(data):
    at, count = 32, struct.unpack_from("<I", data, 16)[0]
    for _ in range(count):
        code, size = struct.unpack_from("<II", data, at)
        yield at, code
        at += size


STUBS = {
    "v1": """---
archs:           [ i386, x86_64, arm64 ]
platform:        macosx
install-name:    /usr/lib/libone.dylib
current-version: 9
compatibility-version: 1.1
exports:
  - archs:           [ x86_64 ]
    allowed-clients: [ client ]
    re-exports:      [ /usr/lib/libmore.dylib ]
    symbols:         [ _intel, '$ld$hide$os10.4$_intel' ]
  - archs:           [ i386, x86_64, arm64 ]
    symbols:         [ _all ]
    objc-classes:    [ _Thing ]
    objc-ivars:      [ _Thing._count ]
    weak-def-symbols: [ _loose ]
    thread-local-symbols: [ _each ]
...
""",
    "v2": """--- !tapi-tbd-v2
archs: [ x86_64, arm64 ]
uuids: [ 'x86_64: 00000000-0000-0000-0000-000000000000' ]
platform: macosx
flags: [ flat_namespace ]
install-name: "/usr/lib/libt\\x77o.dylib"  # escaped, with a comment
swift-version: 1.1
parent-umbrella: 'It''s'
exports:
- archs: [ arm64, x86_64 ]
  symbols: [ _a, _b,
    # a comment inside a list
    '_c d', "_e#f" ]
  objc-classes: [ _Thing ]
undefineds:
- archs: [ x86_64 ]
  symbols: [ _needed ]
...
""",
    "v3": """--- !tapi-tbd-v3
archs:           [ x86_64, arm64 ]
platform:        zippered
install-name:    '/usr/lib/libthree.dylib'
current-version: 1.2.3
swift-abi-version: 5
exports:
  - archs:           [ arm64 ]
    allowable-clients: [ 'one', two ]
    symbols:         [ _arm ]
    objc-classes:    [ Thing, _TtC3Mod5Thing ]
    objc-eh-types:   [ Thing ]
--- !tapi-tbd-v3
archs:           [ x86_64 ]
platform:        macosx
install-name:    '/usr/lib/libinner.dylib'
exports:
  - archs:           [ x86_64 ]
    symbols:         [ _inner ]
...
""",
    "v4": """--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos, arm64-ios-simulator, arm64e-macos ]
uuids:
  - target:          x86_64-macos
    value:           00000000-0000-0000-0000-000000000000
flags:           [ not_app_extension_safe ]
install-name:    '/System/Library/Frameworks/Four.framework/Versions/A/Four'
current-version: 4.5
parent-umbrella:
  - targets:         [ x86_64-macos, arm64-macos, arm64-ios-simulator, arm64e-macos ]
    umbrella:        Whole
allowable-clients:
  - targets:         [ arm64-macos ]
    clients:         [ Friend ]
reexported-libraries:
  - targets:         [ x86_64-macos, arm64-macos ]
    libraries:       [ '/usr/lib/libinner.dylib', '/usr/lib/libother.dylib' ]
exports:
  - targets:         [ arm64-macos ]
    symbols:         [ _arm ]
    weak-symbols:    [ _loose ]
  - targets:         [ arm64e-macos ]
    symbols:         [ _signed ]
  - targets:         [ x86_64-macos, arm64-macos, arm64e-macos ]
    symbols:         [ _all ]
    objc-classes:    [ Thing ]
    objc-eh-types:   [ Thing ]
    objc-ivars:      [ Thing.count ]
    thread-local-symbols: [ _each ]
reexports:
  - targets:         [ x86_64-macos, arm64-macos ]
    symbols:         [ _passed ]
undefineds:
  - targets:         [ x86_64-macos ]
    symbols:         [ _needed ]
--- !tapi-tbd
tbd-version:     4
targets:         [ x86_64-macos, arm64-macos ]
install-name:    '/usr/lib/libinner.dylib'
exports:
  - targets:         [ x86_64-macos, arm64-macos ]
    symbols:         [ _inner ]
...
""",
    "v5": json.dumps({
        "tapi_tbd_version": 5,
        "main_library": {
            "target_info": [{"target": "x86_64-macos", "min_deployment": "10.14"},
                            {"target": "arm64-macos", "min_deployment": "11"}],
            "install_names": [{"name": "/usr/lib/libfive.dylib"}],
            "current_versions": [{"version": "5.6.7"}],
            "compatibility_versions": [{"version": "5"}],
            "rpaths": [{"targets": ["arm64-macos"], "paths": ["@loader_path"]}],
            "parent_umbrellas": [{"umbrella": "Whole"}],
            "allowable_clients": [{"clients": ["Friend"]}],
            "reexported_libraries": [{"names": ["/usr/lib/libinner.dylib"]}],
            "exported_symbols": [
                {"targets": ["arm64-macos"], "data": {"global": ["_arm"], "weak": ["_loose"]}},
                {"data": {"global": ["_all"], "objc_class": ["Thing"], "objc_eh_type": ["Thing"],
                          "objc_ivar": ["Thing.count"], "thread_local": ["_each"]},
                 "text": {"global": ["_run"], "weak": ["_loose_text"]}}]},
        "libraries": [{
            "target_info": [{"target": "x86_64-macos"}, {"target": "arm64-macos"}],
            "install_names": [{"name": "/usr/lib/libinner.dylib"}],
            "exported_symbols": [{"text": {"global": ["_inner"]}}]}],
    }),
}

# The fields that llvm-nm does not show: the first row, then the others.
DETAILS = {
    ("v1", "x86_64"): (["/usr/lib/libone.dylib", packed("9"), packed("1.1"), "false", ""],
                       [["platform", "1", "0", "0"], ["reexport", "/usr/lib/libmore.dylib"], ["client", "client"]]),
    ("v1", "arm64"): (["/usr/lib/libone.dylib", packed("9"), packed("1.1"), "false", ""], [["platform", "1", "0", "0"]]),
    ("v2", "arm64"): (["/usr/lib/libtwo.dylib", packed("1"), packed("1"), "false", "It's"], [["platform", "1", "0", "0"]]),
    ("v3", "arm64"): (["/usr/lib/libthree.dylib", packed("1.2.3"), packed("1"), "false", ""],
                      [["platform", "1", "0", "0"], ["platform", "6", "0", "0"], ["client", "one"], ["client", "two"]]),
    ("v4", "arm64"): (["/System/Library/Frameworks/Four.framework/Versions/A/Four", packed("4.5"), packed("1"), "false",
                       "Whole"],
                      [["platform", "1", "0", "0"], ["platform", "7", "0", "0"], ["reexport", "/usr/lib/libinner.dylib"],
                       ["reexport", "/usr/lib/libother.dylib"], ["client", "Friend"]]),
    ("v5", "arm64"): (["/usr/lib/libfive.dylib", packed("5.6.7"), packed("5"), "false", "Whole"],
                      [["platform", "1", packed("11"), "0"], ["reexport", "/usr/lib/libinner.dylib"],
                       ["runpath", "@loader_path"], ["client", "Friend"]]),
    ("v5", "x86_64"): (["/usr/lib/libfive.dylib", packed("5.6.7"), packed("5"), "false", "Whole"],
                       [["platform", "1", packed("10.14"), "0"], ["reexport", "/usr/lib/libinner.dylib"],
                        ["client", "Friend"]]),
}

# Each is one change to a stub that must be refused, with part of the error.
BAD_STUBS = [
    ("v4", "tbd-version:     4", "tbd-version:     9", "expected version 4"),
    ("v4", "!tapi-tbd", "!tapi-tbd-v7", "unknown kind of stub"),
    ("v4", "undefineds:", "surprises:", "unknown key surprises"),
    ("v4", "[ _arm ]", "[ _arm", "unfinished list"),
    ("v4", "[ _arm ]", "[ '_arm ]", "string continues"),
    ("v4", "[ _arm ]", "[ *anchor ]", "unsupported YAML"),
    ("v4", "[ _arm ]", "{ _arm: 1 }", "unsupported YAML"),
    ("v4", "4.5", "4.5.6.7", "invalid version"),
    ("v4", "4.5", "4.256", "invalid version"),
    ("v4", "arm64-macos, arm64-ios-simulator, arm64e-macos ]\nuuids", "arm64-ios-simulator ]\nuuids", "is not for arm64"),
    ("v3", "zippered", "amiga", "unknown platform"),
    ("v3", "install-name:    '/usr/lib/libthree.dylib'", "flags: []", "missing install-name"),
    ("v3", "current-version: 1.2.3", "current-version: 1\ncurrent-version: 2", "repeated key"),
    ("v5", '"tapi_tbd_version": 5', '"tapi_tbd_version": 6', "expected version 5"),
    ("v5", '"_run"', '["_run"]', "not a string"),
    ("v5", '"_run"', '"_run', ""),
]


def documents(source):
    """LLVM shows only the first library of a stub, so give it each on its own."""
    if source.startswith("{"):
        stub = json.loads(source)
        return [json.dumps({"tapi_tbd_version": 5, "main_library": x}) for x in [stub["main_library"], *stub["libraries"]]]
    return [d.removesuffix("...\n") + "...\n" for d in re.split(r"^(?=---)", source, flags=re.MULTILINE)[1:]]


def check_stubs(work):
    count = 0
    paths = {}
    for version, source in STUBS.items():
        path = paths[version] = work / f"{version}.tbd"
        path.write_text(source)
        expected = {}
        for i, document in enumerate(documents(source)):
            alone = work / f"{version}.{i}.tbd"
            alone.write_text(document)
            # Each architecture starts with `NAME (for architecture ARCH):`.
            for block in re.split(r"\n(?=\n)", text(run(tool("llvm-nm"), alone))):
                head, *rows = block.strip("\n").splitlines()
                head = re.fullmatch(r"(.*) \(for architecture (\w+)\):", head)
                # A name without an address is undefined.
                expected[head[1], head[2]] = {(name, kind == "W") for r in rows
                                              for at, kind, name in [r.split(" ", 2)] if at}
        for arch in ("x86_64", "arm64", "arm64e"):
            libraries = read(arch, [path])[str(path)]
            want = {}
            for (name, a), v in expected.items():
                # LLD lets arm64 and arm64e use each other's names.
                if a == arch or "x86" not in arch and a in ("arm64", "arm64e"):
                    want.setdefault(name, set()).update(v)
            same(f"{path}: {arch}: libraries", [x[0][2] for x in libraries], list(want))
            for rows in libraries:
                exports = [r for r in rows if r[0] == "export"]
                same(f"{path}: {arch}: {rows[0][2]}", sorted((r[1], r[2] == "true") for r in exports),
                     sorted(want[rows[0][2]]))
                for r in exports:
                    assert (r[3] == "true") == (r[1] == "_each"), r
                count += len(exports)
            if (version, arch) in DETAILS:
                first, others = DETAILS[version, arch]
                same(f"{path}: {arch}", [libraries[0][0][2:]] + [r for r in libraries[0][1:] if r[0] != "export"],
                     [first] + others)
    # Old stubs list simulators as devices.
    old = work / "ios.tbd"
    old.write_text(STUBS["v2"].replace("macosx", "ios"))
    for arch, platform, works in (("arm64", 2, True), ("arm64", 7, False), ("x86_64", 7, True), ("x86_64", 2, False)):
        [[row, *_]] = read(arch, [old], platform)[str(old)]
        assert (row[0] == "library") == works, (arch, platform, row)
    bad = []
    for i, (version, before, after, message) in enumerate(BAD_STUBS):
        assert before in STUBS[version], before
        bad.append(work / f"bad{i}.tbd")
        bad[-1].write_text(STUBS[version].replace(before, after, 1))
    for (path, [[row, *_]]), case in zip(read("arm64", bad).items(), BAD_STUBS):
        assert row[0] == "error" and case[3] in row[2], (case, row)
    print(f"read {len(STUBS)} text stubs with {count} exports as LLVM does, and refused {len(bad)}")
    return list(paths.values())


def check_families(work, pool):
    """Which architectures' names a link can use, as both linkers see it."""
    stub_archs = ("arm64", "arm64e", "x86_64", "x86_64h")

    def compare(arch, entry, listed):
        # Cases run at once, so each needs its own files.
        case = f"family-{arch}-{entry}-{len(listed)}"
        stub, out = work / f"{case}.tbd", work / f"{case}.dylib"
        targets = ", ".join(f"{a}-macos" for a in listed)
        stub.write_text(f"--- !tapi-tbd\ntbd-version: 4\ntargets: [ {targets} ]\ninstall-name: /l\nexports:\n"
                        f"  - targets: [ {entry}-macos ]\n    symbols: [ _only ]\n...\n")
        found = ["export", "_only", "false", "false"] in read(arch, [stub])[str(stub)][0]
        for name, linker in LINKERS.items():
            link = subprocess.run([linker, "-arch", arch, "-platform_version", "macos", "13", "13", "-dylib", "-o",
                                   f"{out}.{name}", work / f"only.{arch}.o", stub], capture_output=True)
            assert (link.returncode == 0) == found, (name, arch, entry, listed, found, link.stderr)
    (work / "only.c").write_text("extern int only; int *p = &only;\n")
    links = ("arm64", "arm64e", "x86_64")
    for arch in links:
        run(CLANG, f"--target={arch}-apple-macos13", "-c", work / "only.c", "-o", work / f"only.{arch}.o")
    cases = [(arch, entry, listed) for arch in links for entry in stub_archs
             for listed in ([entry], [arch, entry]) if len(set(listed)) == len(listed)]
    list(pool.map(lambda case: compare(*case), cases))
    print(f"chose among architectures as LLD and Bald do in {len(cases)} stubs")


def refuses(work, made):
    """Change one field of an object, which must then be refused for that reason."""
    path = next(p for p in made["arm64"] if "edge" in p.name)
    data = path.read_bytes()
    where = {code: at for at, code in commands(data)}
    segment, symtab, indirect = where[0x19], where[2], where[0xb]
    symbols = struct.unpack_from("<I", data, symtab + 8)[0]
    relocations = struct.unpack_from("<I", data, segment + 72 + 56)[0]
    slots = struct.unpack_from("<I", data, indirect + 56)[0]
    cases = [
        (0, "<I", 0xfeedface, "32-bit"),
        (0, "<I", 0x0b17c0de, "LTO"),
        (8, "<I", 2, "object is for arm64e, not arm64"),
        (12, "<I", 4, "expected a dylib"),
        (20, "<I", 1 << 30, "truncated data"),
        (36, "<I", 12, "invalid load command size"),
        (segment + 72 + 40, "<Q", 1 << 40, "truncated data"),
        (segment + 72 + 52, "<I", 40, "alignment 2^40"),
        (segment + 72 + 60, "<I", 1 << 28, "truncated data"),
        (symtab + 12, "<I", 1 << 28, "truncated data"),
        (symbols, "<I", 1 << 30, "unterminated name"),
        (symbols + 5, "<B", 99, "missing section 99"),
        (symbols + 5, "<B", 0, "no section"),
        (symbols + 8, "<Q", 1 << 30, "is outside section"),
        (relocations, "<I", 1 << 31, "scattered"),
        (relocations, "<I", 1 << 20, "inconsistent object"),
        (relocations + 4, "<I", 0x1cffffff, "refers to missing symbol"),
        (slots, "<I", 0xffff, "invalid indirect symbol"),
    ]
    bad = []
    for i, (at, form, new, _) in enumerate(cases):
        changed = bytearray(data)
        struct.pack_into(form, changed, at, new)
        bad.append(work / f"bad{i}.o")
        bad[-1].write_bytes(changed)
    for (_, [[row, *_]]), case in zip(read("arm64", bad).items(), cases):
        assert row[0] == "error" and case[3] in row[2], (case, row)
    print(f"refused {len(cases)} damaged objects")


def damage(work, files, pool):
    """Whatever the bytes are, the reader must answer without a crash."""
    pick = random.Random(26)
    names = {}
    for path in files:
        data = path.read_bytes()
        for i in range(40):
            changed = bytearray(data)
            if i % 4 == 0:
                del changed[pick.randrange(len(data)):]
            else:
                # Headers and tables are where the numbers are.
                limit = len(data) if i % 4 == 1 else min(len(data), 2000)
                for _ in range(pick.randrange(1, 4)):
                    changed[pick.randrange(limit)] = pick.choice((0, 1, 0x7f, 0x80, 0xff, pick.randrange(256)))
            out = work / f"damaged{len(names)}"
            out.write_bytes(changed)
            names[out] = "arm64" if i % 2 else "x86_64"
    jobs = [pool.submit(read, arch, group[i::4]) for arch in TARGETS
            for group in [[p for p, a in names.items() if a == arch]] for i in range(4)]
    refused = sum(x[0][0][0] == "error" for j in jobs for x in j.result().values())
    print(f"answered for {len(names)} changed files, refusing {refused}")


def main():
    with tempfile.TemporaryDirectory() as work, ThreadPoolExecutor(os.cpu_count()) as pool:
        work = Path(work)
        made = objects(work, pool)
        check_objects(made, pool)
        partial = check_partial(work, made)
        for maker in LINKERS:
            check_dylibs(work, made, maker, pool)
        stubs = check_stubs(work)
        check_families(work, pool)
        refuses(work, made)
        small = [p for paths in made.values() for p in paths if p.parent == work]
        damage(work, small + sorted(work.glob("*/*er.*dylib")) + partial + stubs, pool)


if __name__ == "__main__":
    main()
