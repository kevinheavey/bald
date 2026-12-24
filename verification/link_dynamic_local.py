"""Check direct PC-relative fields and local pointers in rebased dynamic images."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from link_dynamic import damaged
from link_dynamic_got import relocations
from link_dynamic_objects import compile_c, link
from link_reference_tools import assemble, compare_file, require, run


# The private names deliberately collide between the two objects.
SOURCE = """
static volatile long visits;
static long array[3] = {1, INITIAL, 3};
static const char *label(void) { return "NAME"; }
static long add(long i) { return array[1] + ++visits + i; }

long *NAME_cell = &array[1];
long (*NAME_fn)(long) = add;
const char *NAME_name(void) { return label(); }
long NAME(long i) { return NAME_fn(i); }
"""

CHECK = """
import ctypes as c
import sys
lib = c.CDLL(sys.argv[1])
lib.first_name.restype = lib.second_name.restype = c.c_char_p
assert lib.first_name() == b"first" and lib.second_name() == b"second"
p = c.POINTER(c.c_long).in_dll(lib, "first_cell")
q = c.POINTER(c.c_long).in_dll(lib, "second_cell")
assert c.addressof(p.contents) != c.addressof(q.contents)
assert (p[0], q[0]) == (10, 20)
print(lib.first(1), lib.second(1), lib.first(1))
p[0] += 29
print(lib.first(0), lib.second(0))
"""

START = """
.text
.globl _start
_start:
    movl $20, total(%rip)
    mov total(%rip), %edi
    call double_it@PLT
    mov %eax, %edi
    mov plus_two(%rip), %rax
    call *%rax
    mov %eax, %edi
    mov $60, %eax
    syscall
.data
.globl plus_two
.type plus_two, @object
plus_two: .quad add_two
.size plus_two, .-plus_two
"""

TABLE = """
.text
.globl choose
.type choose,@function
choose:
    lea table(%rip),%rax
    movslq (%rax,%rdi,4),%rcx
    add %rcx,%rax
    jmp *%rax
small: mov $17,%eax
    ret
large: mov $42,%eax
    ret
.size choose,.-choose
.section .rodata,"a",@progbits
.p2align 2
table: .long small-table, large-table
"""


def library(ref, tools, cc):
    for name, initial in [("first", 10), ("second", 20)]:
        compile_c(cc, name+".o", SOURCE.replace("NAME", name).replace("INITIAL", str(initial)))
    for first, last in [("first", "second"), ("second", "first")]:
        flags = ["-shared", "-soname", "count.so", first+".o", last+".o"]
        for name, tool in tools:
            out = Path(f"local-{name}-{first}.so").resolve()
            if tool == ref:
                link(ref, out, flags)
                rows = relocations(out.read_bytes(), ".rela.dyn")
                relatives = [(p, v) for p, k, v in rows if k == 8]
                require(len(relatives) == 4 and len(set(v for _, v in relatives)) == 4, rows)
                first_rel = next(i for i, (_, k, _) in enumerate(rows) if k == 8)
                damaged(ref, out, flags, ".rela.dyn", first_rel*24+16, f"{first}.o:(")
                damaged(ref, out, flags, ".rodata", 1, f"{first}.o:(.text.{first}_name): reference to `.L")
            else:
                run(tool, "-o", out, *flags)
            for mode in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
                actual = run("env", "-i", *mode, sys.executable, "-c", CHECK, out)
                require(actual == "12 22 13\n42 22\n", (actual, out, mode))


def program(ref, tools, cc):
    assemble("start", START)
    compile_c(cc, "arith.o", """
        int total;
        int double_it(int i) { return i+i; }
        int add_two(int i) { return i+2; }
    """)
    args = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "start.o", "arith.o"]
    for name, tool in tools:
        out = Path("pie-"+name).resolve()
        if tool == ref:
            link(ref, out, args)
            [(_, kind, _)] = relocations(out.read_bytes(), ".rela.dyn")
            require(kind == 8 and "JUMP_SLOT" not in run("readelf", "-Wr", out), out)
            damaged(ref, out, args, ".text", 2, "two addresses for arith.o:(.bss.total)")
        else:
            run(tool, "-o", out, *args)
        for env in [{}, {"LD_BIND_NOW": "1"}]:
            p = subprocess.run([out], env=env, capture_output=True, timeout=10)
            require((p.returncode, p.stdout, p.stderr) == (42, b"", b""), (out, p))


def table(ref, tools):
    flags = ["-shared", "-soname", "dispatch.so"]
    args = [*flags, assemble("table", TABLE)]
    for name, tool in tools:
        out = Path(name+".so").resolve()
        run(tool, "-o", out, *args)
        if tool == ref:
            compare_file(ref, out, *args)
            damaged(ref, out, args, ".rodata", 4, "two addresses for table.o:(.text)")
        check = "import ctypes as c, sys; lib=c.CDLL(sys.argv[1]); print(lib.choose(0),lib.choose(1))"
        require(run(sys.executable, "-c", check, out) == "17 42\n", out)
    bad = assemble("unbound", ".text\n.globl get, var\nget: lea var(%rip),%rax\nret\n.data\nvar: .long 1")
    run(ref, "-o", "bad", *flags, bad, failure="cannot refer to var, recompile with -fPIC")
    far = assemble("far", """
        .text
        .globl get
        get: lea far(%rip),%rax
        ret
        .bss
        .skip 2147483648
        far: .long 0
    """)
    run(ref, "-o", "bad", *flags, far, failure="against .bss is out of range")
    require(not Path("bad").exists(), "published an invalid direct reference")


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
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        table(ref, tools)
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            library(ref, tools, cc)
            program(ref, tools, cc)
    print("Lean local pointers, private names, jump tables and direct PIE references passed")


if __name__ == "__main__":
    main()
