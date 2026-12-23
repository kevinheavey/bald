"""Exercise exported TLS referenced by its own DSO and interposed by an earlier module."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_dynamic_tls_private import DATA, USE, SLOTS, OPTIONS, follow, inspect, observe
from link_libc import INTERP
from link_reference_tools import compare_linked, refuse_linked, rela_entries, require, run, symbol_name


AGREEMENT = """
extern long *owner_x(void), *owner_y(void);
int agrees(void) { return owner_x() == &s5_x && owner_y() == &s5_y; }
"""


def publication(ref, out, args, public):
    inspect(ref, out, args)
    data = out.read_bytes()
    sec = sections(data)
    symtab, length = sec[".dynsym"]
    [idx] = [i for i in range(1, length//24) if symbol_name(data, sec, i, True) == public.encode()]
    sym = symtab+24*idx
    info, other, section, _, size = struct.unpack_from("<BBHQQ", data, sym+4)
    require((info, other, size) == (0x16, 0, 8) and section > 0, "missing global TLS definition")
    rows = {kind: pos for pos, _, kind, index, _ in rela_entries(data, sec, ".rela.dyn") if index == idx}
    require(set(rows) == {16, 17, 18, 36}, "expected named GD, IE and TLSDESC relocations")
    for pos in [sym+4, sym+5, sym+6, sym+8, sym+16, *(p+12 for p in rows.values())]:
        bad = bytearray(data)
        bad[pos] ^= 1
        Path("changed").write_bytes(bad)
        if pos == sym+6:
            # The loader treats both ordinary section numbers as
            # defined. Only SHN_UNDEF changes this lookup.
            compare_linked(ref, "changed")
            struct.pack_into("<H", bad, pos, 0)
            Path("changed").write_bytes(bad)
        refuse_linked(ref, "changed")


def standalone(ref, tools):
    # Code can also publish TLS without taking its address or needing the loader.
    args = ["-shared", "-soname", "own.so", "own.o"]
    build("gcc", "own.o", [], "__thread int item = 42; int f(void) { return 18; }")
    link(ref, "own.so", args)
    require("(NEEDED)" not in run("readelf", "-dW", "own.so"), "spurious dependency")
    code = """
import ctypes as c
lib = c.CDLL("./own.so")
assert c.c_int.in_dll(lib, "item").value == 42 and lib.f() == 18
"""
    run(sys.executable, "-c", code)
    for tool in tools:
        run(tool, "-o", "other.so", "--eh-frame-hdr", *args)
        compare_linked(ref, "other.so")
    code = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
lib.f.restype = c.c_void_p
assert c.addressof(c.c_int.in_dll(lib, "item")) == lib.f()
"""
    for attr, shown in [("weak", ["WEAK", "DEFAULT"]), ('visibility("protected")', ["GLOBAL", "PROTECTED"])]:
        build("gcc", "own.o", [], f"__attribute__(({attr})) __thread int item; int *f(void) {{ return &item; }}")
        for i, tool in enumerate([ref, *tools]):
            out = Path(f"{shown[0]}-{i}.so")
            run(tool, "-o", out, "--eh-frame-hdr", *args, INTERP)
            # GNU ld names a protected definition in its relocations, which the comparison cannot follow yet.
            if tool == ref or attr == "weak":
                compare_linked(ref, out)
            rows = run("readelf", "--dyn-syms", "-W", out).splitlines()
            [row] = [row.split() for row in rows if row.endswith(" item")]
            require(row[3:6] == ["TLS", *shown], row)
            run(sys.executable, "-c", code, out.resolve())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    flags = ["-ffunction-sections", "-fdata-sections"]
    with tempfile.TemporaryDirectory() as root, chdir(root):
        standalone(ref, tools[1:])
        # The dependency offers both names. One is defined in the root
        # as well and has references both here and in different files.
        build("gcc", "vars.o", [], "__thread long s5_x = 42; __thread long s5_y;")
        build("gcc", "owner.o", [], SLOTS.replace("MODEL", "owner"))
        link(ref, "tls.so", ["-shared", "-soname", "tls.so", "vars.o", "owner.o", INTERP])
        build("gcc", "ie.o", [*flags, "-ftls-model=initial-exec"], SLOTS.replace("MODEL", "ie"))
        build("gcc", "desc.o", [*flags, "-mtls-dialect=gnu2"], SLOTS.replace("MODEL", "desc"))
        for cc, public in [("gcc", "s5_x"), (args.clang, "s5_y")]:
            build("gcc", "over.o", flags, f"__thread long {public} = 91;")
            out = Path("override.so")
            run(ref, "-o", public+".so", "-shared", "-soname", out, "over.o")
            Path(public+".so").replace(out)
            body = USE + AGREEMENT + f"\n__thread long {public}" + (" = 42;" if public == "s5_x" else ";")
            build(cc, "data.o", [*flags, "-fplt"], DATA)
            build(cc, "use.o", [*flags, "-fno-plt"], body)
            objects = ["data.o", "use.o", "ie.o", "desc.o"]
            if public == "s5_y":
                objects.reverse()
            options = [*OPTIONS, *objects, "tls.so", INTERP]
            for tool in tools:
                image = Path(f"root-{public}-{Path(tool).name}.so")
                run(tool, "-o", image, *options)
                compare_linked(ref, image)
                follow(ref, image, options)
                if tool == ref:
                    publication(ref, image, options, public)
                for early in [False, True]:
                    preload = (str(out.resolve())+":" if early else "")+str(image.resolve())
                    run("env", f"LD_LIBRARY_PATH={root}", f"LD_PRELOAD={preload}",
                        sys.executable, Path(__file__).resolve(), "--observe", image.resolve(),
                        public, "early" if early else "self")
    print("Exported TLS passed same-object and cross-object calls, preemption and live TLS words")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]), sys.argv[3], sys.argv[4] == "early")
    else:
        main()
