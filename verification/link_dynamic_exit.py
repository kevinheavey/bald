"""Compare modeled and native exit codes of independently linked PIEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic_code import API, build, execute
from link_dynamic_objects import link
from link_dynamic_versions import PROVIDER
from link_libc import INTERP
from link_reference_tools import assemble, run


INTEGER = (PROVIDER.replace("lea (%rdi,%rdi),%eax", "mov %rdi,%rax; add %rdi,%rax")
           .replace("lea 4(%rdi),%eax", "lea 4(%rdi),%rax"))
START = """
.text
nop
.globl _start
_start:
    mov $17, %edi
    call previous@PLT
    mov %rax, %rdi
    call *op@GOTPCREL(%rip)
    mov %rax, %rdi
    call op@PLT
    cmp $42, %rax
    jne fail
    mov %eax, %edi
    mov $60, %eax
    syscall
fail:
    mov $1, %edi
    mov $60, %eax
    syscall
.symver previous,op@API_1
"""
PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]
DSO = ["-shared", "-soname", API, "--version-script=api.map"]


def compare(ref, app, args, lib, *, n=42, failure=None):
    run(ref, "--compare-exit", app, str(n), *args, "--against", lib, failure=failure)


def rejected(ref, first, app, args, other):
    compare(ref, app, args, other, n=41, failure="different call trace or exit status")
    compare(ref, app, args, other, n=256, failure="exit status must fit")
    link(ref, "diff.so", [*DSO, assemble("diff", INTEGER.replace("lea 4", "lea 5"))])
    compare(ref, app, args, "diff.so", failure="selected functions differ")
    hook = INTEGER + """
.text
before: ret
.section .init_array,"aw",@init_array
.quad before
"""
    link(ref, "constructor.so", [*DSO, assemble("hook", hook)])
    compare(ref, app, args, "constructor.so", failure="event 1 (call and startup callback)")
    for tag, code in [
            ("unknown", START.replace("mov $17, %edi", "nop")),
            ("volatile", START.replace("mov %rax, %rdi", "nop", 1)),
            ("memory", START.replace("cmp $42, %rax", "mov (%rax), %rax")),
            ("loop", START.replace("jne fail", "jmp .")),
            ("syscall", START.replace("mov $60, %eax", "mov $39, %eax")),
            ("unused", START.replace("mov $17, %edi", "jmp fail"))]:
        args = [*PIE, assemble(tag, code), first]
        link(ref, tag, args)
        compare(ref, tag, args, first, n=1 if tag == "unused" else 42,
                failure="expected an executed imported call" if tag == "unused"
                else "unknown address operand" if tag == "volatile"
                else "unsupported or incomplete execution")


def test(ref, tools):
    Path("api.map").write_text("API_1 {}; API_2 {} API_1;\n")
    first = Path("first")
    first.mkdir()
    link(ref, first/API, [*DSO, assemble("api", INTEGER)])
    # Vary stub sharing, cold and repeated dispatch, and the exit syscall.
    sources = [
        ("mixed", START),
        ("plt", START.replace("*op@GOTPCREL(%rip)", "op@PLT")),
        ("got", START.replace("previous@PLT", "*previous@GOTPCREL(%rip)")
         .replace("op@PLT", "*op@GOTPCREL(%rip)").replace("mov %eax, %edi", "lea 256(%rax), %rdi")
         .replace("mov $60", "mov $231")),
    ]
    for name, code in sources:
        obj = assemble(name, code)
        link(ref, first/name, [*PIE, obj, first/API])
        execute(first/name, False)
    for i, (tool_name, tool) in enumerate(tools):
        d = Path(tool_name)
        d.mkdir()
        obj = assemble("alt", ".text\n.fill "+str(20+i)+",1,0x90\n"+INTEGER)
        build(tool, ref, d/API, [*DSO, obj])
        for name, _ in sources:
            for mode in ["now", "lazy"]:
                out = d/(name+"-"+mode)
                flags = [*PIE, name+".o"]
                build(tool, ref, out, ["-z", mode, *flags, d/API])
                compare(ref, out, ["-z", "lazy" if mode == "now" else "now", *flags, first/API], d/API)
                execute(out, False)
                if not i and name == "mixed" and mode == "lazy":
                    rejected(ref, first/API, out, [*flags, first/API], d/API)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools)
    print("Lean checked PIE entries, versioned calls, integer returns and native exit status 42")


if __name__ == "__main__":
    main()
