"""Select TLS providers in GNU and LLD order, then resolve the retained symbol."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile

from link_dynamic_needed import needed
from link_dynamic_tls_use import compare_library
from link_dynamic_objects import compile_c, link
from link_libc import ARGS
from link_reference_tools import compare_file, driver_arguments, require, run

LOAD = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
print(lib.read_value())
"""


def inputs(ref):
    for name, value in [("one", 31), ("two", 42), ("unused", 77)]:
        variable = "other" if name == "unused" else "val"
        obj = name+".o"
        compile_c("gcc", obj, f"__thread int {variable} = {value};")
        link(ref, name+".so", ["-shared", "-soname", name+".so", obj])
    compile_c("gcc", "code.o", "extern __thread int val; int read_value(void) { return val; }")
    compile_c("gcc", "entry.o", "extern int read_value(void); int main(void) { return read_value(); }")
    compile_c("gcc", "empty.o", "int empty = 0;")
    compile_c("gcc", "regular.o", "int main(void) { return 42; }")


def shared(ref, bald, flavor):
    tools = [("lean", ref, ["--flavor", flavor]), ("system", flavor, [])]
    if bald:
        tools.append(("bald", bald, ["--flavor", flavor]))
    earlier = ["one.so"] if flavor == "ld.lld" else ["two.so"]
    cases = [
        ("empty.o one.so code.o unused.so two.so", earlier),
        ("code.o unused.so two.so one.so", ["two.so"]),
        ("code.o one.so two.so --no-as-needed unused.so", ["one.so", "unused.so"]),
        ("empty.o two.so code.o two.so one.so", ["two.so"]),
    ]
    for i, (inputs, expected) in enumerate(cases):
        fixed = ["-rpath", "$ORIGIN", "-shared", "-soname", "client.so", "--as-needed"]
        options = [*fixed, *inputs.split()]
        # LLD lets later objects use a library. GNU ld needs the objects first.
        same = [*fixed, *sorted(inputs.split(), key=lambda s: not s.endswith(".o"))]
        for linker, tool, flags in tools:
            out = Path(f"{flavor}-{i}-{linker}.so").resolve()
            compare_library(ref, tool, out, options, flags=flags,
                            same=same if flavor == "ld.lld" else None)
            if tool == ref:
                run(ref, *flags, "--check", out, *options)
            libs = needed(out)
            require(libs == expected + ["ld-linux-x86-64.so.2"],
                    (tool, options, libs, expected))
            value = run("env", "-u", "LD_LIBRARY_PATH", sys.executable, "-c", LOAD, out)
            require(int(value) == (31 if expected[0] == "one.so" else 42), (libs, value))
    if flavor == "ld.bfd":
        run(ref, "-o", "bad", "-shared", "-soname", "bad.so", "--as-needed",
            "empty.o", "one.so", "code.o", failure="unresolved TLS import")
        require(not Path("bad").exists(), "used a discarded library")


def pie(ref, flavor):
    options = ["-rpath", "$ORIGIN", *ARGS, "--as-needed", "one.so", "entry.o", "code.o",
               "unused.so", "two.so"]
    out = Path(flavor+"-main").resolve()
    run(ref, "--flavor", flavor, "-o", out, *options)
    run(ref, "--flavor", flavor, "--check", out, *options)
    gnu = flavor == "ld.bfd"
    other = "ld.lld" if gnu else "ld.bfd"
    run(ref, "--flavor", other, "--check", out, *options, failure="uncaught exception")
    expect = "two.so" if gnu else "one.so"
    require(needed(out) == ["libc.so.6", expect, "ld-linux-x86-64.so.2"], needed(out))
    driver = ["gcc", "-pie", "-Wl,-rpath,$ORIGIN,--as-needed"]
    files = ["one.so", "entry.o", "code.o", "unused.so", "two.so"]
    run(*driver, "-fuse-ld="+flavor[3:], "-o", "other", *files)
    # LLD acts as if the objects came first.
    objects_first = sorted(files, key=lambda s: not s.endswith(".o"))
    for order, good in [(files, gnu), (objects_first, not gnu)]:
        compare_file(ref, "other", *driver_arguments(*driver, *order), failure=None if good else "link-reference: different libraries")
    for image in [out, Path("other").resolve()]:
        p = subprocess.run([image], env={}, capture_output=True, timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (42 if gnu else 31, b"", b""), p)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        inputs(ref)
        for flavor in ["ld.bfd", "ld.lld"]:
            shared(ref, bald, flavor)
            pie(ref, flavor)
        link(ref, "ordinary", [*ARGS, "--as-needed", "regular.o", "unused.so"])
        require(needed("ordinary") == ["libc.so.6"], "kept an unused TLS provider")
    print("TLS dependencies passed GNU and LLD order, repeated providers and forced retention")


if __name__ == "__main__":
    main()
