"""Compare mutable object bytes across providers, partial aliases and nested returns."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from link_dynamic_chain import DATA as DATA_NAME, LEAF as LEAF_NAME, START, WRAPPER as WRAPPER_NAME, chain, check
from link_dynamic_objects import compile_c
from link_dynamic_scope import library
from link_reference_tools import assemble, run


WRAPPER = """
.text
.globl wrapper
.type wrapper,@function
wrapper:
    sub $8,%rsp
    mov cells@GOTPCREL(%rip),%rax
    mov %rax,%rdi
    mov $2,%esi
    call answer@PLT
    mov tail@GOTPCREL(%rip),%rdx
    mov (%rdx),%rax
    add $8,%rsp
    ret
.size wrapper,.-wrapper
"""

DATA = """
.data
.balign 8
.globl cells, tail
.type cells,@object
.type tail,@object
cells: .quad 42
tail: .quad 40
.size cells,16
.size tail,8
"""

LEAF = """
.text
.globl answer
.type answer,@function
answer:
    BODY
    ret
.size answer,.-answer
"""


def leaf(name, body):
    return assemble(name, LEAF.replace("BODY", body))


def mutations(ref, tools, clang):
    Path(DATA_NAME+".map").write_text("V3 { global: cells; tail; };")
    variant = "forward-stores"
    Path(LEAF_NAME+".map").write_text("V1 { global: answer; };")
    Path(WRAPPER_NAME+".map").write_text("V2 { global: wrapper; };")
    assemble("start", START)
    assemble(variant, WRAPPER)
    assemble(variant+"-data", DATA)

    def compare_all(name, source, other):
        args, _ = chain(ref, ref, Path("ref-write-"+name), variant, data=True, answer=source)
        for tag, tool in tools:
            directory = Path(tag+"-write-"+name)
            _, files = chain(tool, ref, directory, variant, data=True, now=True, answer=other)
            check(ref, args, directory, files)
        return args

    for ty, index in [("long", 1), ("int", 2)]:
        source = f"{ty} answer({ty} *p, {ty} n){{return p[{index}] += n;}}"
        compile_c("gcc", "bump.o", source)
        compile_c(clang, "other-bump.o", source)
        compare_all(ty, "bump.o", "other-bump.o")

    modify = leaf("add", "addq $2,8(%rdi); mov 8(%rdi),%rax")
    compare_all("add", modify, leaf("expanded", "mov 8(%rdi),%rax; add $2,%rax; mov %rax,8(%rdi); mov 8(%rdi),%rax"))
    body = "lea 8(%rdi),%rcx; movq $0,(%rcx); movw $258,(%rcx); movb $42,(%rcx); movzwl (%rcx),%eax"
    split = leaf("overlap", body)
    compare_all("overlap", split, split)
    direct = leaf("set", "movq $42,8(%rdi); mov $42,%eax")
    args = compare_all("direct", direct, direct)
    dead = leaf("overwritten", "movq $99,8(%rdi); movq $42,8(%rdi); mov $42,%eax")
    alt = Path("overwritten")
    _, files = chain(ref, ref, alt, variant, data=True, answer=dead)
    check(ref, args, alt, files, "event 3 (store values 42 and 99)")
    # Preserve the final status and every loaded value. Only which other
    # name sees the write changes. Check the lost alias independently.
    assemble(variant+"-data", DATA.replace("cells: .quad 42\ntail: .quad 40", "tail:\ncells: .quad 42\n.quad 40"))
    changed = Path("different-alias")
    _, files = chain(ref, ref, changed, variant, data=True, answer=direct)
    check(ref, args, changed, files, "event 3 (store byte aliases)")

    alt = Path("ref-write-direct")

    def reject(label, obj, code, reason):
        # Do not run the non-writable, reserved or out-of-range stores.
        data, callee = Path(label+"-data.so"), Path(label+"-fn.so")
        run("ld.bfd", "-o", data, *library(DATA_NAME, obj))
        run(ref, "-o", callee, *library(LEAF_NAME, leaf(label, code)))
        check(ref, args, alt, [alt/WRAPPER_NAME, data, callee], reason)

    for section in (".rodata", ".data.rel.ro"):
        obj = assemble("protect", DATA.replace(".data", ".section "+section))
        reject("protect"+section, obj, "movq $42,8(%rdi); mov $42,%eax", "write outside writable object")
    obj = assemble("pointer", DATA.replace("tail: .quad 40", "tail: .quad .Ltarget\n.Ltarget:"))
    reject("relocated", obj, "movq $42,8(%rdi); mov $42,%eax", "write outside writable object")
    obj = assemble("clean", DATA)
    reject("over", obj, "movq $42,12(%rdi); mov $42,%eax", "write outside writable object")
    reject("unknown", obj, "mov %rdi,8(%rdi); mov $42,%eax", "unknown store operand")

    # Revisit the same cell through more than one instruction budget.
    # Both loops start at 40, reach 298 and exit with its low byte, 42.
    # Only the expanded loop exhausts the default budget. Every restart
    # must begin with the original data and record the same 258 stores.
    loop = "mov $258,%ecx; 1: incq 8(%rdi); sub $1,%ecx; jne 1b; mov 8(%rdi),%rax"
    short = leaf("increment", loop)
    split_loop = loop.replace("incq 8(%rdi)", "mov 8(%rdi),%rax; add $1,%rax; mov %rax,8(%rdi)")
    expanded = leaf("split-increment", split_loop)
    assemble(variant+"-data", DATA)
    args, _ = chain(ref, ref, Path("compact-loop"), variant, data=True, answer=short)
    other = Path("expanded-loop")
    _, files = chain(dict(tools).get("bald", "ld.lld"), ref, other, variant, data=True, now=True, answer=expanded)
    check(ref, args, other, files, "instruction budget exhausted")
    run(ref, "--compare-exit", other/"app", "42", "--until-exit", *args, "--against", *files)

    # Two calls and 258 load/store pairs agree. A redundant store
    # before the final load changes only the trace, after a retry.
    extra = leaf("extra", split_loop.replace("jne 1b;", "jne 1b; movq $298,8(%rdi);"))
    changed = Path("extra-store")
    _, files = chain(ref, ref, changed, variant, data=True, answer=extra)
    run(ref, "--compare-exit", changed/"app", "42", "--until-exit", *args, "--against", *files,
        failure="event 519 (load and store)")

    # The initial read must see a zero from BSS. The increment preserves
    # CF from the preceding comparison even though it updates ZF.
    assemble(variant+"-data", DATA.replace(".data", ".bss").replace(".quad 42", ".zero 8")
             .replace(".quad 40", ".zero 8"))
    flags = leaf("flags", """
    addq $41,8(%rdi)
    cmpq $42,8(%rdi)
    incq 8(%rdi)
    jae 1f
    cmpb $42,8(%rdi)
    jne 1f
    movzbl 8(%rdi),%eax
    ret
1:  movq $1,8(%rdi)
    mov $1,%eax
""")
    compare_all("bss", flags, flags)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        mutations(ref, tools, args.clang)
    print("Lean checked stores, alias overlap, BSS, repeated mutations, nested calls and protected ranges")


if __name__ == "__main__":
    main()
