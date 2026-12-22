"""Follow captured Bald commands through a fresh Lean link and both loaded .data images."""

import argparse
from contextlib import chdir
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from dyn_proof import matrix as native_matrix
from lean_replay import lean_command
from link_reference_tools import assemble, require, run
from proof_mir import emit_mir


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
        run(ref, "-o", lib+".so", "-shared", "-soname", lib+".so", "--version", lib.upper()+"_1", obj)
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


def capture(i, bald, ref, driver, retain, reverse, mode, moved):
    lld = driver == "ld.lld"
    libs = (["right.so", "left.so"] if reverse else ["left.so", "right.so"]) + ["tail.so"]
    args = ["--flavor", driver]
    native, reference = f"native{i}.so", f"lean{i}.so"
    output = ["-shared", "--hash-style=both", "-soname", native]
    grouped = mode.startswith("group")
    report = mode == "group-report"
    if grouped:
        obj = "group-reordered.o" if mode == "group-reordered" else "group.o"
        roles = [obj, "--start-group", "branch.a", "node.a", "--end-group"]
        files = [obj, "node.a", "branch.a", "node.o", "unused.o", *libs]
        # LLD breaks equal arrival times by physical order unless the
        # extraction report requires the ordered engine.
        swapped = lld and not report
        objects = [obj, *(["branch.o", "node.o"] if swapped else ["node.o", "branch.o"])]
    else:
        objects = roles = [mode+".o"]
        files = [*objects, *libs]
        swapped = False
    flags = ["--why-extract=why"] if report else []
    if moved:
        flags.append("--section-start=.data=0x7000")
    argv = [*args, "--gc-sections", retain, *flags, *roles, *libs, *output, "-o", native]
    run(bald, *argv)
    # The standalone writer receives regular objects. The joint replay
    # independently selects these same bytes from the captured command.
    opts = ["--gc-sections", "-z", "relro", retain, *output, *objects, *libs]
    run(ref, *args, "-o", reference, *opts)
    run(ref, *args, "--check", reference, *opts)
    for out in [reference, native]:
        actual = run("env", "-i", "LD_LIBRARY_PATH=.", sys.executable, "-c", OBSERVE,
                     "./"+out, mode, "reverse" if swapped else "forward")
        require(actual.strip() == f"{40 if reverse else 17} 2 True", (out, actual))
    return dict(argv=argv, files=files, reference=reference,
                moved=moved, reordered=lld and mode.endswith("reordered"),
                nativeOrder=not moved and (mode == "plain" or (mode == "added" and not lld)))


def replay(mir, path, mode):
    cmd = lean_command("LinkReferenceDynamicPublicationReplay")
    subprocess.run([*cmd, mir, path.name, mode], cwd=path.parent, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", nargs="?", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--commands", type=Path, help="verify existing captured commands and images")
    args = parser.parse_args()
    if args.commands:
        if args.reference or args.bald:
            parser.error("--commands uses existing images and takes no linker arguments")
        commands = args.commands.resolve()
    else:
        if not args.reference or not args.bald:
            parser.error("the test matrix requires the reference linker and --bald")
        ref, bald = args.reference.resolve(), args.bald.resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        root = Path.cwd()
        mir = root / "retention.mir"
        emit_mir("bald-layout-dyn-loader", mir)
        if args.commands:
            replay(mir, commands, "verify")
            return
        inputs(ref)
        cases = itertools.product(["ld.bfd", "ld.lld"], ["--as-needed", "--no-as-needed"],
                                  [False, True], ["plain", "added", "group", "group-report",
                                                  "reordered", "group-reordered"], [False, True])
        captures = [capture(i, bald, ref, *case) for i, case in enumerate(cases)]
        manifest = root / "commands.json"
        manifest.write_text(json.dumps(captures))
        replay(mir, manifest, "matrix")
        # Also consume the original two-field capture format.
        manifest.write_text(json.dumps([dict(argv=c["argv"], files=c["files"]) for c in captures[:4]]))
        replay(mir, manifest, "verify")
        # Feed the original native suite to the joint checker unchanged.
        # It has a discarded .data.dead reference affecting GNU retention.
        corpus = root/"native"
        corpus.mkdir()
        native_matrix(bald, corpus)
        replay(mir, corpus/"commands.json", "verify")


if __name__ == "__main__":
    main()
