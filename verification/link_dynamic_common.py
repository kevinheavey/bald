"""Tentative data, aligned BSS, symbol resolution, GC and archive extraction."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_admission import dlopen, link, status
from link_dynamic_archives import PIE, inputs
from link_dynamic_ifunc import dynsym
from link_reference_tools import assemble, compare_file, hosted, require, run, versioned


CHECK = r"""
import ctypes, sys
lib = ctypes.CDLL("./"+sys.argv[1])
at = ctypes.addressof(ctypes.c_int.in_dll(lib, "value"))
size, align = map(int, sys.argv[2:4])
assert at % align == 0
assert not any(ctypes.string_at(at, size))
assert lib.answer() == 42
assert ctypes.c_int.from_address(at).value == 42
assert lib.answer() == 84
"""


def compile_c(name, source, pic="-fPIC"):
    run("gcc", "-x", "c", "-O2", "-fcommon", pic, "-fno-asynchronous-unwind-tables",
        "-c", "-o", name+".o", "-", source=source)
    return name+".o"


def storage(path, size, align, marker=True):
    image = Path(path).read_bytes()
    off, = dynsym(image, b"value")
    kind, _, idx, addr, length = struct.unpack_from("<BBHQQ", image, off+4)
    sh = struct.unpack_from("<Q", image, 40)[0] + idx*64
    section_type, flags, base, _, n = struct.unpack_from("<IQQQQ", image, sh+4)
    require((kind, length, section_type, flags, addr % align) == (0x11, size, 8, 3, 0) and
            base <= addr and addr+length <= base+n, (path, addr, length, section_type, flags, n))
    if marker:
        b, = dynsym(image, b"prefix")
        start, span = struct.unpack_from("<QQ", image, b+8)
        require(start+span <= addr or addr+length <= start, (path, start, span, addr))
    run("env", "-i", sys.executable, "-c", CHECK, path, str(size), str(align))


def cases(ref, tools):
    source = compile_c("common", "int value; int answer(void){return value += 42;}")
    big = assemble("large", ".comm value,131077,16")
    aligned = assemble("aligned", ".comm value,32,4096")
    prefix = assemble("prefix", """
.bss
.globl prefix
.type prefix,@object
prefix: .zero 13
.size prefix,13
""")
    for j, objects in enumerate([[source], [source, prefix, big, aligned], [aligned, big, prefix, source]]):
        for k, tool in enumerate(tools):
            name = f"common-{j}-{k}.so"
            args = ["--hash-style=both", "-z", "norelro", "-shared", "-soname", name, *objects]
            run(*tool, "-o", name, *args)
            storage(name, 131077 if j else 4, 4096 if j else 4, bool(j))
            require(Path(name).stat().st_size < 131077, "BSS became file data")
            if not j:
                compare_file(ref, name, *args)
            if k == 0:
                compare_file(ref, name, *args)
    for typ in ["weak", "globl"]:
        other = assemble(typ, f".data\n.{typ} value\n.type value,@object\nvalue: .long 17\n.size value,4")
        for j, objects in enumerate([[source, other], [other, source]]):
            for k, tool in enumerate(tools):
                name = f"override-{typ}-{j}-{k}.so"
                run(*tool, "-o", name, "-shared", "-soname", name, *objects)
                require(dlopen(name) == ("42" if typ == "weak" else "59"), (name, tool, dlopen(name)))
    version = ["-shared", "-soname", "ver.so", versioned("V"), source, big]
    link(ref, "v.so", *version)
    storage("v.so", 131077, 16, False)
    change = [*version, aligned, prefix]
    run(ref, "--repair", "v.so", "-o", "repaired.so", *change)
    link(ref, "fresh.so", *change)
    require(Path("fresh.so").read_bytes() == Path("repaired.so").read_bytes(), change)
    storage("repaired.so", 131077, 4096)
    image = bytearray(Path("fresh.so").read_bytes())
    off, = dynsym(image, b"value")
    image[off+8] ^= 4
    Path("damaged").write_bytes(image)
    compare_file(ref, "damaged", *change, failure="link-reference: ")
    empty = assemble("empty", ".comm empty,0,8")
    link(ref, "empty.so", "-shared", "-soname", "empty.so", empty)
    image = Path("empty.so").read_bytes()
    off, = dynsym(image, b"empty")
    require(struct.unpack_from("<Q", image, off+16)[0] == 0, "zero-length COMMON")
    # An alignment above the size of a page.
    wide = [source, assemble("wide", ".comm value,8,8192")]
    link(ref, "wide.so", "-shared", "-soname", "wide.so", *wide)
    storage("wide.so", 8, 8192, False)


def gc(ref):
    extra = assemble("unused", ".comm dead,280000,64\n.hidden dead")
    options = ["-soname", "gc.so", "common.o", extra]
    link(ref, "full.so", "-shared", *options)
    link(ref, "gc.so", "--gc-sections", "-shared", *options)
    for path in ("full.so", "gc.so"):
        require(dlopen(path) == "42", path)
    require(sections(Path("full.so").read_bytes())[".bss"][1] > 280000 and
            sections(Path("gc.so").read_bytes())[".bss"][1] == 4, "per-name COMMON GC")
    Path("hide.map").write_text("{ global: answer; local: *; };")
    args = ["--gc-sections", "-shared", *options[:2], "--version-script", "hide.map", *options[2:]]
    link(ref, "private.so", *args)
    require(not dynsym(Path("private.so").read_bytes(), b"value") and dlopen("private.so") == "42", args)
    link(ref, "pie", "--gc-sections", *PIE, "main-bare.o", "common.o", extra)
    require(status("pie") == 42, "PIE COMMON")
    app = compile_c("main", "int value; int main(void){return value+42;}", "-fPIE")
    for j, opt in enumerate([[], ["--gc-sections"]]):
        name = "libc-"+str(j)
        link(ref, name, *hosted(*opt, app))
        require(status(name) == 42, name)


def copy(ref):
    provider = assemble("provider", """
.data
.globl addend
.type addend,@object
addend: .long 42
.size addend,4
""")
    link(ref, "copy.so", "-shared", "-soname", "copy.so", provider)
    code = compile_c("copy", "int value; extern int addend; int main(void) {return value+addend;}", "-fPIE")
    args = hosted("-rpath", "$ORIGIN", code, "aligned.o", "copy.so")
    link(ref, "with-copy", *args)
    require("R_X86_64_COPY" in run("readelf", "-Wr", "with-copy") and status("with-copy") == 42,
            "COMMON changed COPY storage")


def archives(ref, bald):
    run("ar", "rcs", "strong.a", "globl.o")
    run("ar", "rcs", "tentative.a", "common.o")
    for mode in ["ld.bfd", "ld.lld"]:
        tools = [[ref, "--flavor", mode], [mode]] + ([[bald, "--flavor", mode]] if bald else [])
        for j, args in enumerate([["common.o", "strong.a"], ["tentative.a"], ["strong.a", "common.o"]]):
            for k, tool in enumerate(tools):
                name = f"{mode}-{j}-{k}"
                run(*tool, "-o", name, *PIE, "main-bare.o", *args)
                # GNU ld and Bald also extract a member that defines a tentative name. The reference does not yet.
                expected = 59 if j == 0 and mode == "ld.bfd" and tool[0] != ref else 42
                require(status(name) == expected, (tool, args, status(name), expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    tools = [[ref], ["ld.bfd"], ["ld.lld"]] + ([[bald]] if bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs()
        cases(ref, tools)
        gc(ref)
        copy(ref)
        archives(ref, bald)
    print("Checked COMMON resolution, archive upgrades, BSS extent, alignment, zeroes, GC and repair")


if __name__ == "__main__":
    main()
