"""Exercise local binding and runtime search order on versioned ELF DSOs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import compile_c, link
from link_reference_tools import require, run


DEFS = """
int storage = 7;
__attribute__((weak)) int process(int n) { return n + 3; }
"""

CALLER = """
extern int process(int), external(void), storage;
int (*saved)(int) = process;
int *pointer = &storage;
int direct(void) { return process(2)+storage+external(); }
"""

GOT = """
extern int process(int), external(void), storage;
int indirect(void) { return process(2)+storage+external(); }
"""

CHECK = """
import ctypes as c, sys
lib = c.CDLL(sys.argv[1])
f = c.CFUNCTYPE(c.c_int, c.c_int).in_dll(lib, "saved")
p = c.POINTER(c.c_int).in_dll(lib, "pointer")
print(lib.direct(), lib.indirect(), f(2), p[0], lib.process(2), c.c_int.in_dll(lib, "storage").value)
"""

MODES = [("default", [], 45, 22, 20), ("functions", ["-Bsymbolic-functions"], 28, 5, 20),
         ("all", ["-Bsymbolic"], 15, 5, 7), ("reset", ["-Bsymbolic", "-Bno-symbolic"], 45, 22, 20)]


def setup(ref):
    compile_c("gcc", "deps.o", "int external(void){return 30;}")
    link(ref, "deps.so", ["-shared", "-soname", "deps.so", "--version", "DEP_1", "deps.o"])
    compile_c("gcc", "override.o", """
        int process(int n) {return n+20;}
        int storage = 20;
        int external(void) {return 3;}
    """)
    link(ref, "override.so", ["-shared", "-soname", "override.so", "override.o"])
    compile_c("gcc", "defs.o", DEFS)
    compile_c("gcc", "caller.o", CALLER)
    run("gcc", "-fPIC", "-O2", "-fno-plt", "-x", "c", "-c", "-o", "indirect.o", "-", source=GOT)
    Path("test.map").write_text("TEST_1 { global: *; };\n")


def altered(ref, out, args):
    image = bytearray(Path(out).read_bytes())
    p, size = sections(image)[".dynamic"]
    flags, = [q for q in range(p, p+size, 16) if struct.unpack_from("<Q", image, q)[0] == 30]
    image[flags+8] ^= 2
    Path("changed").write_bytes(image)
    run(ref, "--check", "changed", *args, failure="dynamic publication differs")
    run(ref, "--compare-data", "changed", *args, failure="symbolic binding differs")


def check(ref, tools):
    for mode, flags, total, func, value in MODES:
        for when in ["now", "lazy"]:
            args = ["-z", when, "-rpath", "$ORIGIN", "-shared", "-soname", "test.so", *flags,
                    "--version-script=test.map", "caller.o", "indirect.o", "defs.o", "deps.so"]
            for tool, driver in tools:
                out = Path(f"{tool}-{mode}-{when}.so").resolve()
                if tool == "lean":
                    link(ref, out, args)
                    if mode == "all":
                        altered(ref, out, args)
                else:
                    run(driver, "-o", out, *args)
                tags = run("readelf", "-Wd", out)
                require(("SYMBOLIC" in tags) == (mode == "all"), (tool, mode, tags))
                rows = run("readelf", "-Wr", out)
                require(("process@@TEST_1" in rows) == (mode in ["default", "reset"]),
                        (tool, mode, rows))
                require(("storage@@TEST_1" in rows) == (mode != "all"), (tool, mode, rows))
                require("external@DEP_1" in rows, rows)
                for env, expected in [([], "42 42 5 7 5 7"),
                                      (["LD_PRELOAD=./override.so"], f"{total} {total} {func} {value} 5 7")]:
                    actual = run("env", "-i", *env, sys.executable, "-c", CHECK, out).strip()
                    require(actual == expected, (tool, mode, env, actual, expected))
    # The compared bytes are identical. The DF_SYMBOLIC bit alone differs.
    for name, tool in tools:
        out = name+"-data.so"
        opts = ["-shared", "-soname", "data.so", "defs.o"]
        run(tool, "-o", out, "-Bsymbolic", *opts)
        run(ref, "--compare-data", out, "-Bsymbolic", *opts)
        run(ref, "--compare-data", out, *opts, failure="symbolic binding differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("bfd", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        setup(ref)
        check(ref, tools)
    print("Lean symbolic binding passed versioned PLT, GOT, pointer, override and flag comparisons")


if __name__ == "__main__":
    main()
