"""Check an archive-backed C++ dependency through publication, startup and exit."""

import argparse
from contextlib import chdir
from itertools import product
from pathlib import Path
import tempfile

from dyn_namespace import close, load, simulate
from dyn_namespace_lookup import query
from link_dynamic_chain import PIE
from link_dynamic_scope import execute
from link_dynamic_startup import START
from link_dynamic_unique import cpp
from link_reference_tools import assemble, compare_file, require, run


LIBRARIES = ["extra.so", "bump.so", "state.so"]

# The first initializer reads the inline variable and adds it to
# zero-initialized COMMON storage. A second DSO calls a third to add 27.
STATE = """
.comm sum1,8,8
.text
seed:
    mov uniq@GOTPCREL(%rip),%rcx
    mov (%rcx),%eax
    mov sum1@GOTPCREL(%rip),%rcx
    add %rax,(%rcx)
    ret
.globl answer
.type answer,@function
answer:
    mov sum1@GOTPCREL(%rip),%rdx
    mov (%rdx),%rax
    ret
.size answer,.-answer
.section .init_array,"aw",@init_array
    .balign 8
    .quad seed
"""
BUMP = """
.text
.globl bump
.type bump,@function
bump:
    mov sum1@GOTPCREL(%rip),%rdx
    addq $27,(%rdx)
    ret
.size bump,.-bump
"""
EXTRA = """
.text
adjust:
    sub $8,%rsp
    call bump@PLT
    add $8,%rsp
    ret
.section .init_array,"aw",@init_array
    .balign 8
    .quad adjust
"""


def inputs():
    for name, body in [("caller", START), ("state", STATE), ("bump", BUMP), ("extra", EXTRA)]:
        assemble(name, body)
    Path("state.map").write_text("V1 { global: a*s*er; s*m[0-9]; un[iq]*; read_*; local: *; };\n")
    for value in (15, 271):
        first = cpp("first"+str(value), "read_uniq", value, False)
        run("ar", "crs", f"first{value}.a", first)
        cpp("other"+str(value), "read_other", value, False)


def inspect():
    files = [*LIBRARIES, "app"]
    denied, = simulate(files, [load("state")])
    require(denied["event"] == "failed" and not denied["frames"], denied)
    # NOOPEN forbids a first explicit mapping. A direct handle may
    # still reuse the NODELETE object admitted by the PIE's startup.
    ops = [["startup", "app"], load("state", "no-load"),
           query("handle", "state", 1, "uniq", "V1"),
           query("handle", "state", 1, "read_uniq", "V1"),
           query("handle", "state", 1, "read_other", "V1"), close("state", 1)]
    trace = simulate(files, ops)
    require([s["event"] for s in trace] == ["started", "opened", "found", "found", "found", "closed"], trace)
    require(all(s["owner"] == "state.so" and s["version"] == "V1" for s in trace[2:5]), trace)
    entry, = trace[-1]["unique"]
    require(entry == dict(name="uniq", owner="state.so", address=trace[2]["target"]), entry)
    require(set(LIBRARIES) <= set(trace[0]["permanent"]), trace[0])


def graph(ref, tool, flavor, gc, packed, value):
    def link(name, *args):
        cmd = [tool] if tool == flavor else [tool, "--flavor", flavor]
        run(*cmd, "-o", name, *args)
        compare_file(ref, name, "--flavor", flavor, *args)
        if tool == ref:
            run(*cmd, "--check", name, *args)

    flags = ["--hash-style=both", "-z", "relro", "-z", "now" if packed else "lazy"]
    shared = ["-shared", "-rpath", "$ORIGIN", "-z", "origin", "-z", "nodelete", "-z", "nodlopen", *flags]
    if gc:
        shared += ["--gc-sections"]
    if packed:
        shared += ["-z", "pack-relative-relocs"]
    link("state.so", *shared, "-soname", "state.so", "--version-script=../state.map",
         "../state.o", f"../first{value}.a", f"../other{value}.o")
    link("bump.so", *shared, "-soname", "bump.so", "../bump.o", "state.so")
    link("extra.so", *shared, "-soname", "extra.so", "../extra.o", "bump.so", "state.so")
    root = [*PIE, *flags, "../caller.o"]
    link("app", *root, *LIBRARIES)
    execute(Path("app"))
    inspect()
    return root


def compare(ref, bald, base):
    inputs()
    for i, (flavor, gc, packed) in enumerate(product(("ld.bfd", "ld.lld"), (False, True), (False, True))):
        original = base/f"lean{i}"
        original.mkdir()
        with chdir(original):
            root = graph(ref, ref, flavor, gc, packed, 15)
        args = [*root, *(original/lib for lib in LIBRARIES), "--against", *LIBRARIES]
        for label, tool in [("system", flavor), ("bald", bald)]:
            for value in ([15, 271] if gc and packed else [15]):
                other = base/f"{label}{i}-{value}"
                other.mkdir()
                with chdir(other):
                    graph(ref, tool, flavor, gc, packed, value)
                    cmd = [ref, "--flavor", flavor]
                    # Both 15 + 27 and 271 + 27 have exit byte 42.
                    # The first observed data load distinguishes them.
                    fail = "event 2 (load values 15 and 271)" if value == 271 else None
                    run(*cmd, "--compare-exit", "app", "42", *args, failure=fail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    ref, bald = args.reference.resolve(), args.bald.resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        compare(ref, bald, Path(tmp))
    print("Matched versioned C++ archive data through startup and rejected equal-exit constructor changes")


if __name__ == "__main__":
    main()
