"""Run freestanding programs from several linkers beside the Lean linker's own.

The Lean interpreter follows each program into its libraries and expects the same
calls, loads, stores and exit status. The programs also run natively.
"""

import argparse
import subprocess
import tempfile
from contextlib import chdir
from pathlib import Path

from link_libc import INTERP
from link_reference_tools import assemble, require, run

START = """
.globl _start
_start:
    nop
    call wrapper@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""
WRAP = """
.globl wrapper
.type wrapper,@function
wrapper:
    sub $8,%rsp
    call answer@PLT
    add $8,%rsp
    ret
.size wrapper,.-wrapper
"""
# The constructor and the function change data that another library reads.
STORE = """
extern long cells[];
__attribute__((constructor, visibility("hidden"))) void before(void) { cells[0] = 40; }
long answer(void) { cells[1] = 2; return cells[0] + cells[1]; }
"""
LOOP = """
.globl answer
.type answer,@function
answer:
    mov $COUNT,%ecx
1:  sub $1,%rcx
    jne 1b
    mov $42,%eax
    ret
.size answer,.-answer
"""
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]


def compile_c(name, source):
    path = name + ".o"
    run("gcc", "-O2", "-fPIC", "-fcf-protection=none", "-fno-asynchronous-unwind-tables", "-x", "c", "-c", "-o", path, "-", source=source)
    return path


def build(tool, d, leaf, start="start.o", now=False):
    """Link the program and three libraries. Returns the libraries in search order."""
    d.mkdir()
    flags = ["-z", "now" if now else "lazy", "--hash-style=both"]
    libs = {"data.so": ["cells.o"], "leaf.so": [leaf, d/"data.so"], "wrap.so": ["wrap.o", d/"leaf.so"]}
    for name, inputs in libs.items():
        run(tool, "-o", d/name, *flags, "-shared", "-soname", name, "-rpath", "$ORIGIN", "-rpath-link", d, *inputs)
    command = [*flags, *PIE, "-rpath-link", d, start, d/"wrap.so", d/"leaf.so"]
    run(tool, "-o", d/"app", *command)
    return [d/"wrap.so", d/"leaf.so", d/"data.so"], command


def test(ref, tools):
    assemble("start", START)
    assemble("indirect", START.replace("wrapper@PLT", "*wrapper@GOTPCREL(%rip)"))
    assemble("wrap", WRAP)
    compile_c("cells", "long cells[] = {1, 1};")
    compile_c("store", STORE)
    compile_c("late", STORE.replace("cells[1] = 2;", "*(volatile long *)&cells[1] = 3; cells[1] = 2;"))
    assemble("long", LOOP.replace("COUNT", "2500"))
    assemble("short", LOOP.replace("COUNT", "800"))
    ran = 0

    def both(own, command, other, status=42, app=None, failure=None):
        nonlocal ran
        ran += failure is None
        run(ref.with_name("SystemLinkRunMain"), str(status), app or other[0].parent/"app", *(f"--with={p}" for p in own),
            *(f"--against={p}" for p in other), *command, failure=failure)

    for leaf, start in [("store.o", "start.o"), ("store.o", "indirect.o"), ("long.o", "start.o")]:
        name = f"{leaf[:-2]}-{start[:-2]}"
        own, command = build(ref, Path("own-"+name), leaf, start)
        for tag, tool in tools:
            for now in [False, True]:
                d = Path(f"{tag}-{name}-{now}")
                other, _ = build(tool, d, "short.o" if leaf == "long.o" else leaf, start, now)
                p = subprocess.run([d/"app"], timeout=5, check=False)
                require(p.returncode == 42, (d, p))
                # The comparison expects the same time of binding.
                both(own, ["-z", "now", *command[2:]] if now else command, other)
        both(own, command, other, 41, Path(f"{tools[0][0]}-{name}-False/app"), failure="different call trace or exit status")
    # An extra store changes no result, but another library could see it.
    own, command = build(ref, Path("own"), "store.o")
    other, _ = build(tools[0][1], Path("changed"), "late.o")
    both(own, command, other, failure="event")
    # The call goes to a slot of another function.
    assemble("two", START.replace("call wrapper@PLT", "call wrapper@PLT\n    call answer@PLT"))
    own, command = build(ref, Path("two"), "store.o", "two.o")
    other, _ = build(tools[0][1], Path("swapped"), "store.o", "two.o")
    app = bytearray(Path("swapped/app").read_bytes())
    calls = [i for i in range(len(app)-9) if app[i] == app[i+5] == 0xe8]
    require(len(calls) == 1, calls)
    i = calls[0]
    first, second = (int.from_bytes(app[p+1:p+5], "little") for p in (i, i+5))
    app[i+1:i+5], app[i+6:i+10] = (second+5).to_bytes(4, "little"), (first-5).to_bytes(4, "little")
    Path("swapped/app").write_bytes(app)
    both(own, command, other, failure="differs")
    return ran


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory(prefix="link-run-") as tmp, chdir(tmp):
        ran = test(ref, tools)
    print(f"{ran} programs ran the same way as the Lean linker's own")


if __name__ == "__main__":
    main()
