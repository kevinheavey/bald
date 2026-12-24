"""Distinguish ET_DYN startup roots from loadable dependencies, including indirect edges."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile

from dyn_namespace import simulate
from link_dynamic_archives import PIE, inputs
from link_dynamic_host_scope import opens
from link_reference_tools import assemble, check_link, compare_file, require, run


OPEN = """
import ctypes, sys
try:
    handle = ctypes.CDLL("./"+sys.argv[1])
except OSError as e:
    print("refused", e)
else:
    print(handle.answer())
"""


def dlopen(name):
    return run("env", "-i", sys.executable, "-c", OPEN, name).strip()


def link(ref, name, *args):
    run(ref, "-o", name, *args)
    check_link(ref, name, *args)


def status(name):
    return subprocess.run(["./"+name], env={}, capture_output=True, timeout=10).returncode


def executable(ref, bald):
    inputs()
    name = "provider.so"
    direct = [*PIE, "main-bare.o", name]
    run("ld.bfd", "-shared", "-soname", name, "lib-bare.o", "-o", name)
    link(ref, "caller", *direct)
    require(status("caller") == 42 and dlopen(name) == "42", "ordinary shared provider")
    wrapper = assemble("wrap", """
.text
.globl through
.type through,@function
through: jmp answer@PLT
.size through,.-through
""")
    run("ld.bfd", "-shared", "-rpath", "$ORIGIN", "-soname", "wrap.so",
        "-o", "wrap.so", wrapper, name)
    via = assemble("via", """
.text
.globl _start
.type _start,@function
_start: call through@PLT
mov %eax,%edi
mov $60,%eax
syscall
.size _start,.-_start
""")
    transitive = ["-rpath-link", ".", *PIE, via, "wrap.so"]
    link(ref, "indirect", *transitive)
    require(status("indirect") == 42, "startup dependency")
    libraries = ["--with=wrap.so", f"--with={name}"]
    runner = ref.with_name("SystemLinkRunMain")
    run(runner, "both", "indirect", *libraries, *transitive)
    images = ["wrap.so", name, "lib-bare.so"]
    require(simulate(images, [["load", "wrap.so"]])[0]["event"] == "opened", images)

    # Same ELF type, SONAME and export. The replacement is a PIE.
    run("ld.bfd", *PIE, "-soname", name, "--export-dynamic-symbol=answer",
        "-o", name, "main-bare.o", "lib-bare.o")
    require(status(name) == 42 and "PIE" in run("readelf", "-Wd", name), "invalid PIE control")
    require("position-independent executable" in dlopen(name), "glibc admitted the PIE")
    require(status("caller") == status("indirect") == 127, "glibc startup admitted the PIE")
    for tool in [["ld.bfd"]] + ([[bald, "--flavor", "ld.bfd"]] if bald else []):
        run(*tool, "-o", "bad", *direct, failure="executable")
    # Linkers do not refuse an indirect dependency, but no loader can open it.
    for tool in ("ld.bfd", ref):
        run(tool, "-o", "indirect", *transitive)
        require(status("indirect") == 127, "glibc startup admitted the PIE")
    run(runner, "both", "indirect", *libraries, *transitive, failure="incompatible dependency")
    for args in (direct, [*PIE, "main-bare.o", "--as-needed", name]):
        run(ref, "-o", "bad", *args, failure="found an executable")
        require(not Path("bad").exists(), "published a PIE as a dependency")
    compare_file(ref, "caller", *direct, failure="found an executable")
    run(ref, "--repair", "caller", "-o", "bad", *direct, failure="found an executable")
    require(not Path("bad").exists(), "repair admitted an executable dependency")

    started, = simulate(images, [["startup", name]])
    require(started["event"] == "started" and started["permanent"] == [name], started)
    simulate(images, [["startup", "wrap.so"]], failure="position-independent executable")
    ops = [["load", "lib-bare.so"], ["load", name], ["load", "wrap.so"], ["close", "lib-bare.so", "1"]]
    first, second, third, closed = simulate(images, ops)
    for record in [second, third]:
        require(record["event"] == "failed" and "position-independent executable" in record["reason"], record)
        for key in ["frames", "handles", "permanent", "globals"]:
            require(record[key] == first[key], record)
    require(not closed["frames"], closed)
    plugin = ["-shared", "-soname", "plugin.so", wrapper]
    link(ref, "plugin.so", *plugin)
    require("Found 1 names" in opens(ref, name, plugin), "plugin of a PIE")

    # STT_GNU_IFUNC selects the mixed provider reader after the ordinary
    # reader rejects its type. The fallback must apply the same role check.
    resolver = assemble("ifunc", """
.text
.globl choose
.type choose,@gnu_indirect_function
choose: lea implementation(%rip),%rax
ret
.size choose,.-choose
implementation: ret
""")
    run("ld.bfd", *PIE, "-soname", name, "-E", "-o", name,
        "main-bare.o", "lib-bare.o", resolver)
    run(ref, "-o", "bad", *direct, failure="found an executable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    options = parser.parse_args()
    ref = options.reference.resolve()
    bald = options.bald.resolve() if options.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        executable(ref, bald)
    print("Checked PIE hosts and startup roots, direct and transitive rejection, repair and rollback")


if __name__ == "__main__":
    main()
