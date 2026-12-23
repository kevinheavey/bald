"""Compare Bald's links of small data-only libraries with our own, and what their pointers hold once loaded."""

import argparse
from contextlib import chdir
import itertools
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_reference_tools import assemble, compare_file, refuse_flips, rela_entries, require, run, versioned


# Each invocation gets a fresh glibc namespace. Check actual pointers,
# including a pair of hidden archive members that point to one another.
OBSERVE = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
foo = c.c_long.in_dll(lib, "foo")
bar = c.c_long.in_dll(lib, "bar")
f, b = c.addressof(foo), c.addressof(bar)
mode = sys.argv[2]
if mode.startswith("group"):
    words = c.c_void_p * 3
    root = words.in_dll(lib, "anchor")
    start = c.addressof(root)
    order = (48, 24) if sys.argv[3] == "reverse" else (24, 48)
    m, n = (start+off for off in order)
    ok = (list(root) == [m, f, b] and list(words.from_address(m)) == [f-8, b+8, n]
          and list(words.from_address(n)) == [f+8, b, m])
elif mode == "reordered":
    baz = c.c_long.in_dll(lib, "baz")
    z = c.addressof(baz)
    root = (c.c_void_p * 6).in_dll(lib, "anchor")
    ok = list(root) == [f, b+8, 37, f-8, b, z] and baz.value == 9
else:
    root = (c.c_void_p * 4).in_dll(lib, "anchor")
    ok = list(root) == ([f, f, b, b] if mode == "plain" else [f, b+8, f-8, b])
print(foo.value, bar.value, ok)
"""


def table(name, values, hidden=True):
    visibility = f".hidden {name}" if hidden else ""
    return f"""
.data
.balign 8
.globl {name}
{visibility}
.type {name},@object
{name}: .quad {values}
.size {name},.-{name}
"""


def inputs(ref):
    for lib, symbol, value in [("left", "foo", 17), ("right", "foo", 40), ("tail", "bar", 2)]:
        source = table(symbol, f"{value},0", False)
        if lib == "tail":
            source += table("baz", "9", False)
        obj = assemble(lib, source)
        run(ref, "-o", lib+".so", "-shared", "-soname", lib+".so", versioned(lib.upper()+"_1"), obj)
    for name, values in [("plain", "foo,foo,bar,bar"), ("added", "foo,bar+8,foo-8,bar"),
                         ("group", "node,foo,bar")]:
        assemble(name, table("anchor", values, False))
    # Declaration order differs from live relocation order. Preserve
    # the shared version index of bar and baz when renumbering imports.
    assemble("reordered", ".globl baz,bar,foo\n"+table("anchor", "foo,bar+8,37,foo-8,bar,baz", False))
    assemble("group-reordered", ".globl bar,foo\n"+table("anchor", "node,foo,bar", False))
    assemble("node", table("node", "foo-8,bar+8,branch"))
    assemble("branch", table("branch", "foo+8,bar,node"))
    assemble("unused", table("unused", "absent"))
    run("ar", "crsT", "node.a", "node.o", "unused.o")
    run("ar", "crs", "branch.a", "branch.o", "unused.o")


def damaged(ref, path, args):
    """Change what each symbol and relocation says."""
    data = path.read_bytes()
    sec = sections(data)
    symbols, size = sec[".dynsym"]
    positions = []
    for i in range(1, size//24):
        row = symbols+24*i
        section, = struct.unpack_from("<H", data, row+6)
        # The name, the version and the address of an export.
        positions += [row, sec[".gnu.version"][0]+2*i] + ([row+8] if section else [])
    for row, _, _, index, _ in rela_entries(data, sec, ".rela.dyn"):
        positions += [row, row+12 if index else row+16]
    refuse_flips(ref, path, args, positions)


def check(ref, bald, driver, retain, reverse, mode, moved):
    libs = (["right.so", "left.so"] if reverse else ["left.so", "right.so"]) + ["tail.so"]
    grouped = mode.startswith("group")
    report = mode == "group-report"
    if grouped:
        inputs = ["group-reordered.o" if mode == "group-reordered" else "group.o",
                  "--start-group", "branch.a", "node.a", "--end-group"]
    else:
        inputs = [mode+".o"]
    args = ["--flavor", driver, "--gc-sections", retain, *inputs, *libs,
            "-shared", "--hash-style=both", "-soname", "out.so"]
    # The comparison does not depend on where a section is. Like LLD, Bald orders members that
    # arrive together as they lie in the archives, unless it reports why it extracts them.
    own = [*(["--section-start=.data=0x7000"] if moved else []), *(["--why-extract=why"] if report else [])]
    for command, out, swap in [([bald, *args, *own], Path("native.so"), grouped and driver == "ld.lld" and not report),
                               ([ref, *args], Path("lean.so"), False)]:
        run(*command, "-o", out)
        compare_file(ref, out, *args)
        actual = run("env", "-i", "LD_LIBRARY_PATH=.", sys.executable, "-c", OBSERVE,
                     "./"+out.name, mode, "reverse" if swap else "forward")
        require(actual.strip() == f"{40 if reverse else 17} 2 True", (out, args, actual))
        if not moved and not reverse:
            damaged(ref, out, args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    ref, bald = args.reference.resolve(), args.bald.resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs(ref)
        modes = ["plain", "added", "group", "group-report", "reordered", "group-reordered"]
        cases = list(itertools.product(["ld.bfd", "ld.lld"], ["--as-needed", "--no-as-needed"],
                                       [False, True], modes, [False, True]))
        for case in cases:
            check(ref, bald, *case)
    print(f"Compared and loaded {2*len(cases)} data-only libraries and refused changed symbols and relocations")


if __name__ == "__main__":
    main()
