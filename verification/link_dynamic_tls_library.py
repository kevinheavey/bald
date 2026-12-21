"""Load one library's TLS and functions through a glibc PIE and a second DSO."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, INTERP, exercise
from link_libc_tls_imports import build as program
from link_reference_tls import tls_header
from link_reference_tools import rela_entries, require, run, symbol_name


# The DSO supplying gd_x is retained through a function alone. The IE
# reference to extra comes from a leaf earlier or later on the link line.
CALLER = """
extern __thread int extra;
extern int *gd_x(void);
int answer(void) { return *gd_x() + extra; }
"""

VARS = "__thread int x = 37; __thread int y __attribute__((aligned(64)));"


def damage(ref, lib):
    data = lib.read_bytes()
    sec = sections(data)
    header, _, _, length, _ = tls_header(data)
    start, size = sec[".dynsym"]
    ids = {symbol_name(data, sec, i, True): i for i in range(1, size//24)}
    x = start+24*ids[b"x"]
    call = start+24*ids[b"gd_x"]
    helper = sec[".gnu.version"][0]+2*ids[b"__tls_get_addr"]
    rows = {kind: p for p, _, kind, i, _ in rela_entries(data, sec, ".rela.dyn") if i == ids[b"x"]}
    tls = struct.unpack_from("<Q", data, header+16)[0]
    for pos, fmt, value in [
            (header+4, "I", 6), (header+48, "Q", 3), (x+16, "Q", 0),
            (x+16, "Q", length+1), (x+8, "Q", length-1), (x+5, "B", 3),
            (call+8, "Q", tls), (call+16, "Q", 1 << 40), (helper, "H", 1),
            (rows[17]+12, "I", ids[b"y"]), (rows[16]+16, "Q", 1),
            (rows[36], "Q", tls), (rows[36], "Q", struct.unpack_from("<Q", data, rows[16])[0])]:
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, pos, value)
        Path("bad.so").write_bytes(bad)
        run(ref, "-o", "invalid", *ARGS, "main.o", "local.o", "bad.so", failure="uncaught exception")
        require(not Path("invalid").exists(), ("accepted damaged library", pos, value))


def clients(ref, tools, tag):
    for i, order in enumerate([["vars.so", "extra.so"], ["extra.so", "vars.so"]]):
        opts = ["-rpath", "$ORIGIN", "-shared", "-soname", "client.so", "--as-needed", "caller.o", *order]
        for tool in tools:
            out = Path(f"client-{tag}-{i}-{Path(tool).name}.so").resolve()
            run(tool, "-o", out, *opts)
            if tool == ref:
                run(ref, "--check", out, *opts)
            require(needed(out) == order, ("lost, repeated or reordered provider", tool, needed(out)))
            code = "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).answer())"
            result = run("env", "-u", "LD_LIBRARY_PATH", sys.executable, "-c", code, out)
            require(int(result) == 42, (tool, result))


def compare(ref, tools, tag):
    # Independent layouts can still reach the same provider object.
    options = ["-shared", "-soname", "reader.so", "-z", "now", "reader.o", "vars.so"]
    for tool in tools:
        out = Path(f"reader-{tag}-{Path(tool).name}.so")
        run(tool, "-o", out, *options)
        run(ref, "--compare-tls", out, *options)


def zero_tail(ref):
    # All storage is zero-filled. Both code paths work without the GD helper.
    build("gcc", "zero-main.o", ["-fPIE"], """
extern __thread int z;
extern int *where(void);
int main(void) {
    if (&z != where() || z) return 1;
    *where() = 42;
    return z;
}
""")
    for name, flag in [("ie", "-ftls-model=initial-exec"), ("desc", "-mtls-dialect=gnu2")]:
        build("gcc", "zero.o", [flag], "__thread int z; int *where(void) { return &z; }")
        lib = Path(name+".so")
        link(ref, lib, ["-shared", "-soname", lib, "zero.o"])
        require(not needed(lib) and tls_header(lib.read_bytes())[2:4] == (0, 4), "expected zero template")
        out = Path("zero-"+name)
        link(ref, out, ["-rpath", "$ORIGIN", *ARGS, "zero-main.o", lib])
        exercise(out, b"")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    tools = [ref, "ld.bfd"] + ([bald] if bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        zero_tail(ref)
        build("gcc", "vars.o", [], VARS)
        build("gcc", "caller.o", ["-ftls-model=initial-exec"], CALLER)
        build("gcc", "reader.o", ["-ftls-model=initial-exec"],
              "extern __thread int x, y; int total(void) { return x + y; }")
        build("gcc", "extra.o", [], "__thread int extra = 5;")
        link(ref, "extra.so", ["-shared", "-soname", "extra.so", "extra.o"])
        lib = Path("vars.so")
        for cc, indirect in [("gcc", False), (args.clang, True)]:
            # The program uses IE, ordinary calls and local-exec. Its
            # provider combines GD and TLSDESC in separate objects.
            program(cc, indirect)
            options = ["-shared", "-soname", lib, "-z", "relro", "-z", "now",
                       "vars.o", "general.o", "desc.o"]
            for tool in tools:
                tag = f"{Path(tool).name}-{Path(cc).name}"
                if tool == ref:
                    link(ref, lib, options)
                    damage(ref, lib)
                else:
                    run(tool, "-o", lib, *options, INTERP)
                require(needed(lib) == [Path(INTERP).name], ("expected resolver dependency", tool))
                clients(ref, tools, tag)
                compare(ref, tools, tag)
                out = Path("main-"+tag)
                flags = ["-rpath", "$ORIGIN", "-z", "now" if indirect else "lazy", "-z", "relro"]
                link(ref, out, [*flags, *ARGS, "local.o", "main.o", "--as-needed", lib])
                require(needed(out) == ["libc.so.6", lib.name], ("repeated dependency", needed(out)))
                exercise(out, b"")
                for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                    run("gcc", option, "-pie", "-o", "other", "local.o", "main.o", lib,
                        "-pthread", "-Wl,-rpath,$ORIGIN")
                    exercise(Path("other"), b"")
                lib.unlink()
    print("TLS and functions from the same DSO passed PIE startup, pthreads and ordered clients")


if __name__ == "__main__":
    main()
