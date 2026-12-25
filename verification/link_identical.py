"""Fold identical functions, and check that programs cannot see the difference."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_output import debug, relocation_values, table, warnings
from link_reference_tools import check_static, require, run, static_link, static_producers


# Each comparison of function addresses adds a power of two to the exit status
# when two functions have the same address.
MAIN = """
typedef int (*fn)(int);
extern int g1(int), g2(int), h1(int), h2(int), even1(int), even2(int), near1(int), near2(int);
extern int other1(int), other2(int), member(int);
extern fn table[3];
extern int same(fn a, fn b);
static __attribute__((noinline)) int local1(int x) { return x * 7 + 3; }
static __attribute__((noinline)) int local2(int x) { return x * 7 + 3; }
__attribute__((noreturn)) void _start(void) {
  __asm__("and $-16, %rsp");
  int sum = g1(1) + g2(2) + h1(1) + h2(2) + local1(1) + local2(2) + even1(4) + even2(5) + near1(1) + near2(1) +
            other1(1) + other2(1) + member(1) + table[0](1) + table[1](2);
  int code = sum == 80 ? 0 : 64;
  code += same(g1, g2) * 1 + (table[0] == table[1]) * 2 + (table[0] != table[2]) * 4 + same(g1, other1) * 8;
  __asm__ volatile("syscall" :: "a"(60), "D"(code));
  __builtin_unreachable();
}
"""
FUNCTIONS = """
typedef int (*fn)(int);
int leaf1(int x) { return x + 2; }
int leaf2(int x) { return x + 2; }
int g1(int x) { return x + 1; }
int g2(int x) { return x + 1; }
int h1(int x) { return leaf1(x) * 2; }
int h2(int x) { return leaf2(x) * 2; }
int even1(int), even2(int);
int odd1(int x) { return x == 0 ? 0 : even1(x - 1) + 0; }
int odd2(int x) { return x == 0 ? 0 : even2(x - 1) + 0; }
int even1(int x) { return x == 0 ? 1 : odd1(x - 1) + 0; }
int even2(int x) { return x == 0 ? 1 : odd2(x - 1) + 0; }
static int one[4] = {1}, two[4] = {2};
int near1(int x) { return one[x - 1]; }
int near2(int x) { return two[x - 1]; }
int k1(int x) { return x * 5; }
int k2(int x) { return x * 5; }
fn table[3] = {k1, k2, k1};
int same(fn a, fn b) { return a == b; }
"""
# The archive member is needed only for `member`. Its constructor-like data
# and its copy of g1 must not disappear with a fold.
MEMBER = """
int other1(int x) { return x + 1; }
int other2(int x) { return x + 1; }
int member(int x) { return other1(x) + 9; }
"""
FLAGS = ["-O2", "-ffunction-sections", "-ffreestanding", "-fno-stack-protector", "-fcf-protection=none", "-fno-inline"]
NEVER = [("g1", "g2"), ("k1", "k2"), ("near1", "near2"), ("g1", "leaf1")]
ALWAYS = [("leaf1", "leaf2"), ("h1", "h2"), ("even1", "even2"), ("odd1", "odd2")]


def compile_all(cc, sources, *flags):
    if cc.startswith("gcc") or cc.startswith("g++"):
        flags = (*flags, "-fno-ipa-icf", "-fno-reorder-functions")
    for name, source in sources.items():
        subprocess.run([cc, *flags, "-c", "-o", name.split(".")[0] + ".o", name], check=True)


def write(sources):
    for name, source in sources.items():
        Path(name).write_text(source)


def link(ref, out, *args):
    Path(out).unlink(missing_ok=True)
    text = run(*static_link(ref), "-o", out, *args)
    check_static(ref, out, *args)
    return text


def addresses(path):
    return {r.split()[2]: int(r.split()[0], 16) for r in run("nm", path).splitlines() if len(r.split()) == 3}


def status(path):
    return subprocess.run([f"./{path}"], timeout=10).returncode


def static(ref, bald):
    producers = static_producers(bald)
    del producers["gnu"]
    if lld := shutil.which("ld.lld"):
        producers["lld"] = [lld]
    sources = {"main.c": MAIN, "functions.c": FUNCTIONS, "member.c": MEMBER}
    write(sources)
    for cc in ("gcc", "clang"):
        for extra in (["-g", "-fno-pic"], ["-fPIC"]):
            compile_all(cc, sources, *FLAGS, *extra)
            Path("libm.a").unlink(missing_ok=True)
            run("ar", "rcs", "libm.a", "member.o")
            inputs = ["main.o", "functions.o", "libm.a"]
            link(ref, "plain", *inputs)
            require(status("plain") == 0, (cc, extra, status("plain")))
            for mode in ("none", "safe", "all"):
                for more in ([], ["--gc-sections"]):
                    text = link(ref, "folded", f"--icf={mode}", "--print-icf-sections", *more, *inputs)
                    require(status("folded") == 0, (cc, extra, mode, status("folded")))
                    where = addresses("folded")
                    require(all(where[a] != where[b] for a, b in NEVER), (cc, mode, where))
                    # GCC does not say which addresses matter.
                    fold = mode == "all" or (mode == "safe" and cc == "clang")
                    require(all((where[a] == where[b]) == fold for a, b in ALWAYS), (cc, extra, mode, where))
                    require(("removing identical section" in text) == fold, (cc, mode, text))
                    require(not any("icf:" in s[0] for s in table("folded")), "published an internal name")
                if mode == "safe":
                    for name, command in producers.items():
                        run(*command, "--icf=safe", "-o", "other", *inputs)
                        require(status("other") == 0, (name, status("other")))
            if "-g" in extra:
                warnings("folded")
                require("leaf1 (x=" in debug("folded", ["break leaf1", "run"]), "debug entry lost its function")
                link(ref, "relocs", "--icf=all", "-q", *inputs)
                require(status("relocs") == 0 and relocation_values("relocs") > 20, "bad emitted relocations")
            link(ref, "kept", "--icf=all", "--keep-unique=leaf2", *inputs)
            where = addresses("kept")
            require(where["leaf1"] != where["leaf2"] and where["h1"] != where["h2"], where)
    link(ref, "wrapped", "--icf=all", "--defsym=unusual=5", *inputs)
    require(status("wrapped") == 0, "absolute symbol")
    run(*static_link(ref), "-o", "bad", "-r", "--icf=all", *inputs, failure="may not be used together")
    Path("x.ld").write_text("SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .rodata : { *(.rodata*) } .eh_frame : { *(.eh_frame) } . = ALIGN(4096);\n"
                            ".text : { *(.text*) } . = ALIGN(4096); .data : { *(.data*) } .bss : { *(.bss*) } }\n")
    link(ref, "scripted", "-T", "x.ld", "--icf=all", *inputs)
    require(status("scripted") == 0, "script with --icf")
    where = addresses("scripted")
    require(all(where[a] == where[b] for a, b in ALWAYS), where)


# Assembler programs that a careless fold would break.
UNWIND = """
.section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
push %rax
{cfi}
pop %rdx
.cfi_def_cfa_offset 8
mov ${value},%eax
ret
.cfi_endproc
"""
SELF = """
.section .text.{name},"ax",@progbits
.globl {name}
{name}:
lea {target}(%rip),%rax
ret
"""


def assemble(name, text):
    Path(name + ".s").write_text(text + '\n.section .note.GNU-stack,"",@progbits\n')
    run("as", "--64", "-o", name + ".o", name + ".s")
    return name + ".o"


def corners(ref):
    start = ".globl _start\n_start:\n" + "".join(f"call {n}\n" for n in ("a", "b", "c", "d", "e", "f"))
    start += "mov $60,%eax\nxor %edi,%edi\nsyscall\n"
    main = assemble("start", start)
    push = ".cfi_def_cfa_offset 16"
    text = "".join([
        UNWIND.format(name="a", cfi=push, value=1),
        UNWIND.format(name="b", cfi=push, value=1),
        # The same code with another unwind rule.
        UNWIND.format(name="c", cfi="", value=1),
        # Another immediate operand.
        UNWIND.format(name="d", cfi=push, value=2),
        # Each function returns its own address through a relocation.
        SELF.format(name="e", target="e"),
        SELF.format(name="f", target="f"),
    ])
    functions = assemble("corners", text)
    link(ref, "corners", "--icf=all", main, functions)
    where = addresses("corners")
    require(where["a"] == where["b"], where)
    require(len({where[n] for n in "acdef"}) == 5, where)
    require(status("corners") == 0, "wrong status")
    # Equal functions in different sections that a jump table refers to.
    table = assemble("jumps", """
.globl _start
_start: lea jumps(%rip),%rbx
mov (%rbx),%rax
cmp 8(%rbx),%rax
sete %dil
movzbl %dil,%edi
mov $60,%eax
syscall
.section .text.p,"ax"
p: ret
.section .text.q,"ax"
q: ret
.data
jumps: .quad p, q
""")
    link(ref, "jumps", "--icf=all", table)
    require(status("jumps") == 0, "folded two functions with visible addresses")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    bald = args.bald and args.bald.resolve(strict=True)
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        static(ref, bald)
        corners(ref)
    print("Lean --icf folds, address comparisons, unwind rules and debug information passed")


if __name__ == "__main__":
    main()
