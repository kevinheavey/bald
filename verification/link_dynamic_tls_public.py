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
from link_dynamic_tls_private import DATA, USE, SLOTS, OPTIONS, inspect, observe
from link_libc import INTERP
from link_reference_tools import rela_entries, require, run, symbol_name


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
        run(ref, "--check", "changed", *args, failure="uncaught exception")
        if pos == sym+6:
            # The loader treats both ordinary section numbers as
            # defined. Only SHN_UNDEF changes this lookup.
            run(ref, "--compare-tls", "changed", *args)
            struct.pack_into("<H", bad, pos, 0)
            Path("changed").write_bytes(bad)
        run(ref, "--compare-tls", "changed", *args, failure="uncaught exception")


def replay(ref, out, objects, trace, override):
    args = [ref.with_name("DynTlsLocalReplay"), out, "trace", *objects]
    Path("trace").write_text(trace)
    run(*args)
    lines = [s.split() for s in trace.splitlines()]
    # Remove the earlier module while keeping exactly the same loaded
    # cells. The use now resolves to the root, at a different TLS offset.
    if override:
        lines[0].pop()
        for row in lines[2:]:
            row.pop()
        Path("trace").write_text("\n".join(" ".join(row) for row in lines)+"\n")
        run(*args, failure="loaded TLS cells")
    else:
        lines[0][1] = lines[0][2]
        Path("trace").write_text("\n".join(" ".join(row) for row in lines)+"\n")
        run(*args, failure="invalid module placement")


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
        run(ref, "--compare-tls", "other.so", *args)
        run(ref, "--compare-unwind", "other.so", *args)
    for attr in ["weak", 'visibility("protected")']:
        build("gcc", "own.o", [], f"__attribute__(({attr})) __thread int item; int *f(void) {{ return &item; }}")
        run(ref, "-o", "bad.so", *args, failure="uncaught exception")
        require(not Path("bad.so").exists(), "published unsupported TLS definition")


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
        link(ref, "tls.so", ["-shared", "-soname", "tls.so", "vars.o", "owner.o"])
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
            options = [*OPTIONS, *objects, "tls.so"]
            for tool in tools:
                image = Path(f"root-{public}-{Path(tool).name}.so")
                runtime = [] if tool == ref else ["--eh-frame-hdr", INTERP]
                run(tool, "-o", image, *options, *runtime)
                run(ref, "--compare-tls", image, *options)
                run(ref, "--compare-unwind", image, *options)
                if tool == ref:
                    run(ref, "--check", image, *options)
                    publication(ref, image, options, public)
                for early in [False, True]:
                    preload = (str(out.resolve())+":" if early else "")+str(image.resolve())
                    trace = run("env", f"LD_LIBRARY_PATH={root}", f"LD_PRELOAD={preload}",
                                sys.executable, Path(__file__).resolve(), "--observe", image.resolve(),
                                public, "early" if early else "self")
                    if tool == ref:
                        replay(ref, image, objects, trace, early)
    print("Exported TLS passed same-object and cross-object calls, preemption and live thread replay")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--observe"]:
        observe(Path(sys.argv[2]), sys.argv[3], sys.argv[4] == "early")
    else:
        main()
