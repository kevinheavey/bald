"""Verify visibility propagation and interposition for regular definitions."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import sys
import tempfile

from link_dynamic import damaged
from link_dynamic_got import relocations
from link_dynamic_objects import compile_c, link
from link_reference_tools import assemble, require, run


DEFS = """
VIS long shared_count=20;
VIS long shared_scale(long n) {return n*2;}
"""

USES = """
extern long shared_count, shared_scale(long);
long *saved_count=&shared_count;
long local_value(void) {return shared_scale(shared_count+1);}
long *local_address(void) {return &shared_count;}
"""

CHECK = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
lib.local_address.restype = c.POINTER(c.c_long)
p = lib.local_address()
q = c.POINTER(c.c_long).in_dll(lib, "saved_count")
assert c.addressof(p.contents) == c.addressof(q.contents)
try:
    value = c.c_long.in_dll(lib, "shared_count")
except ValueError:
    assert sys.argv[2] == "hidden"
    assert not hasattr(lib, "shared_scale")
else:
    assert sys.argv[2] != "hidden"
    assert value.value == 20 and lib.shared_scale(7) == 14
print(p[0], lib.local_value(), lib.direct_call())
q[0] += 2
print(p[0], lib.local_value(), lib.direct_call())
"""


def check(ref, tools, cc):
    compile_c(cc, "override.o", "long shared_count=10; long shared_scale(long n){return n*3;}")
    link(ref, "override.so", ["-shared", "-soname", "override.so", "override.o"])
    run(cc, "-O2", "-fPIC", "-fno-plt", "-x", "c", "-c", "-o", "client.o", "-", source=USES)
    compile_c(cc, "direct.o", "extern long shared_scale(long); long direct_call(void){return shared_scale(21);}")
    for visibility in ["hidden", "protected", "default"]:
        attribute = '__attribute__((visibility("'+visibility+'")))'
        compile_c(cc, "defs.o", DEFS.replace("VIS", attribute))
        flags = ["-shared", "-soname", "test.so", "client.o", "direct.o", "defs.o"]
        for name, tool in tools:
            out = Path(f"{name}-{visibility}.so").resolve()
            if tool == ref:
                link(ref, out, flags)
                rows = relocations(out.read_bytes(), ".rela.dyn")
                if visibility != "default":
                    require(len(rows) == 3 and all(k == 8 for _, k, _ in rows), rows)
                    require(len({v for _, _, v in rows}) == 2, rows)
                    damaged(ref, out, flags, ".rela.dyn", 40, "two addresses for defs.o:(.data.shared_count)")
                else:
                    require([k % 2**32 for _, k, _ in rows] == [1, 6, 6], rows)
            else:
                run(tool, "-o", out, *flags)
            symbols = run("readelf", "-W", "--dyn-syms", out)
            public = [row for row in symbols.splitlines() if "shared_" in row]
            if visibility == "hidden":
                require(not public, public)
            else:
                require(len(public) == 2 and all(visibility.upper() in row for row in public), public)
            for preload in [[], ["LD_PRELOAD="+str(Path("override.so").resolve())]]:
                expected = ("10 33 63\n12 39 63\n" if preload and visibility == "default"
                            else "20 42 42\n22 46 42\n")
                actual = run("env", "-i", *preload, sys.executable, "-c", CHECK, out, visibility)
                require(actual == expected, (out, preload, actual))

    # Visibility on the declaration in a different object must propagate
    # to the definition. An external DSO cannot satisfy that declaration.
    obj = assemble("declaration", """
        .hidden shared_count
        .text
        .globl address_in_image
        .type address_in_image,@function
        address_in_image: lea shared_count(%rip),%rax
        ret
    """)
    flags = ["-shared", "-soname", "merged.so", obj]
    run(ref, "-o", "bad", *flags, "override.so", failure="hidden symbol shared_count is defined in override.so")
    require(not Path("bad").exists(), "bound a hidden reference outside its image")
    for name, tool in tools:
        out = Path(f"decl-{name}.so").resolve()
        run(tool, "-o", out, *flags, "defs.o")
        require("shared_count" not in run("readelf", "-W", "--dyn-syms", out), out)
        code = ("import ctypes as c,sys; f=c.CDLL(sys.argv[1]).address_in_image; "
                "f.restype=c.POINTER(c.c_long); print(f()[0])")
        result = run("env", "-i", "LD_PRELOAD="+str(Path("override.so").resolve()),
                     sys.executable, "-c", code, out)
        require(result == "20\n", out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("gnu", "ld.bfd")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            check(ref, tools, cc)
    print("Lean hidden and protected definitions, propagation, interposition and relative GOT slots passed")


if __name__ == "__main__":
    main()
