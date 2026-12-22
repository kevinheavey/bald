"""Keep the original dependency spelling through archive selection, GC and publication."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from dyn_namespace import simulate
from link_dynamic_admission import link, status
from link_dynamic_archives import PIE, inputs
from link_dynamic_needed import needed
from link_libc import ARGS
from link_reference_tools import assemble, require, run


def check(ref, bald, files, names, flags=(), ext=()):
    for flavor in ["ld.bfd", "ld.lld"]:
        tools = [[ref, "--flavor", flavor], [flavor]]
        if bald:
            tools.append([bald, "--flavor", flavor])
        for i, cmd in enumerate(tools):
            out = f"test-{flavor}-{i}"
            Path(out).unlink(missing_ok=True)
            args = [*flags, *PIE, *files]
            run(*cmd, "-o", out, *args, *ext)
            if cmd[0] == ref:
                run(*cmd, "--check", out, *args, *ext)
            require(needed(out) == names, (cmd, args, needed(out), names))
            require(status(out) == 42, (cmd, args))


def exercise(ref, bald):
    inputs()
    Path("libs").mkdir()
    run("ld.bfd", "-shared", "-o", "plain.so", "lib-bare.o")
    shutil.copyfile("plain.so", "libs/a.so")
    for path in ("plain.so", "./plain.so", "libs/a.so", "libs/../libs/a.so",
                 str(Path("libs/a.so").resolve())):
        check(ref, bald, ["main-bare.o", "--as-needed", path], [path])
    check(ref, bald, ["main-bare.o", "libs/a.so", "archive-bare.a"], ["libs/a.so"], ["--gc-sections"])
    check(ref, bald, ["main-bare.o", "plain.so", "libs/a.so"], ["plain.so", "libs/a.so"])
    check(ref, bald, ["main-bare.o", "./lib-bare.so"], ["lib-bare.so"])
    run("ld.bfd", "-shared", "--version-script", "versions.map", "-o", "libs/v.so", "lib-default.o")
    check(ref, bald, ["main-at.o", "libs/v.so"], ["libs/v.so"], ["-z", "now"])

    args = [*PIE, "main-bare.o", "plain.so"]
    link(ref, "before", *args)
    moved = [*PIE, "main-bare.o", "libs/a.so"]
    run(ref, "--check", "before", *moved, failure="uncaught exception")
    run(ref, "--repair", "before", "-o", "after", *moved)
    link(ref, "fresh", *moved)
    require(Path("after").read_bytes() == Path("fresh").read_bytes(), "old dependency spelling survived")
    run(ref, "--compare-publication", "after", *moved)
    run(ref, "--compare-publication", "after", *moved, "--against", "libs/a.so")
    run(ref, "--compare-publication", "after", *moved, "--against", "plain.so",
        failure="uncaught exception")

    # A wrapper names its own unversioned, unnamed provider by the
    # exact relative path. Only the wrapper is a direct dependency.
    wrap = assemble("wrap", """
.text
.globl relay
.type relay,@function
relay: jmp answer@PLT
.size relay,.-relay
""")
    link(ref, "wrap.so", "-shared", "-soname", "wrap.so", wrap, "libs/a.so")
    start = assemble("entry", """
.text
.globl _start
.type _start,@function
_start: call relay@PLT
mov %eax,%edi
mov $60,%eax
syscall
.size _start,.-_start
""")
    for runtime in (["--runtime", "libs/a.so"], ["--as-needed", "libs/a.so"]):
        link(ref, "via"+runtime[0], *PIE, start, "wrap.so", *runtime)
        require(needed("via"+runtime[0]) == ["wrap.so"] and status("via"+runtime[0]) == 42, runtime)
    record, = simulate(["wrap.so", "libs/a.so"], [["load", "wrap.so"]])
    require([f["name"] for f in record["frames"]] == ["wrap.so", "libs/a.so"], record)
    run("gcc", "-x", "c", "-fPIE", "-fno-asynchronous-unwind-tables", "-O2", "-o", "root.o",
        "-c", "-", source="int answer(void); int main(void) {return answer();}\n")
    link(ref, "startup", *ARGS, "root.o", "libs/a.so")
    require("libs/a.so" in needed("startup") and status("startup") == 42, "unnamed application library")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        exercise(ref, bald)
    print("Checked SONAME and fallback paths in direct, transitive, versioned and repaired links")


if __name__ == "__main__":
    main()
