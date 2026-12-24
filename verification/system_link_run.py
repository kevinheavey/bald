"""Run freestanding programs from several linkers beside the Lean linker's own.

The Lean interpreter follows each program into its libraries and expects the same
calls, loads, stores and exit status. The programs also run natively.
"""

import argparse
import re
import subprocess
import tempfile
from contextlib import chdir
from pathlib import Path

from link_dynamic_host import HOST, USE
from link_libc import INTERP
from link_reference_tools import assemble, require, run
from system_link import driver_arguments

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
# Definitions with a version, with none, and with a hidden name. The program can replace `open`.
NAMES = """
.globl open, shut, _start, one, two, three
.protected shut
.weak open, maybe
.symver one,old@V1
.symver two,old@@V2
.symver three,plain@
one: two: three: open: shut: ret
_start:
    call open@PLT
    call shut@PLT
    call answer@PLT
    call *other@GOTPCREL(%rip)
    mov %eax,%edi
    mov $60,%eax
    syscall
.symver other,answer@V1
.data
.quad open, shut, maybe
.type open,@function
.type shut,@function
"""
ANSWERS = """
.globl first, second
.symver first,answer@V1
.symver second,answer@@V2
.type first,@function
.type second,@function
first: second: mov $42,%eax
    ret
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


# The resolver of `chosen` reads a pointer that the loader has to fill first. `inner` is local to the file.
RESOLVE = """
static int one(void) { return 40; }
static int two(void) { return 2; }
int flag = 1;
extern int *where;
static void *pick(void) { return where && *where ? (void *)one : (void *)two; }
static void *other(void) { return (void *)two; }
int chosen(void) __attribute__((ifunc("pick")));
static int inner(void) __attribute__((ifunc("other")));
int (*volatile first)(void) = chosen;
int *where = &flag;
int answer(void) { return first() + inner(); }
"""
# The host's `answer` is an indirect function.
INDIRECT = HOST.replace("int answer(long n)", 'static int real(long n)') + """
static void *pick(void) { return real; }
int answer(long n) __attribute__((ifunc("pick")));
"""


# Startup functions, a word for the packed table and a name that nobody defines.
HOOKS = """
__attribute__((constructor(200))) static void late(void) {}
__attribute__((constructor(101))) static void early(void) {}
__attribute__((destructor)) static void last(void) {}
extern int gone(void) __attribute__((weak));
int hook(void) { return gone ? gone() : 1; }
int *place(void) { static int n; static int *p = &n; return p; }
"""
# Two names of one variable, a pointer to itself, and data that stays read-only.
SHARED = """
int v[3] = {1, 2, 3};
extern int alias[3] __attribute__((alias("v"))), third[3] __attribute__((weak, alias("v")));
void *self[2] = {self, v};
const int constant = 7;
int other = 9;
int get(void) { return v[0] + other; }
"""
COPIES = """
extern int v[3], alias[3], other;
extern void *self[2];
extern const int constant;
int get(void);
void _start(void) {
    v[0] = 5;
    int r = alias[0] + constant + other + (self[0] == self) + (self[1] == alias) + get() + 5;
    __asm__("syscall" :: "a"(60), "D"(r));
}
"""


def versions(path):
    """The rows and version records, without addresses, in any order."""
    rows = run("readelf", "-W", "--dyn-syms", path).splitlines()
    text = run("readelf", "-VW", path)
    hidden = len(re.findall(r"\b1h\b", text))
    kept = [row.split()[3:] for row in rows if "GLOBAL" in row or "WEAK" in row]
    # Section numbers differ, but not whether there is a section.
    return sorted([*r[:3], r[3] if r[3] in ("UND", "ABS") else "", *r[4:]] for r in kept), hidden, re.findall(r"Flags: (\w+).*?Name: (\S+)", text)


def names(ref, tools):
    """What a loader reads as the names and versions of a file."""
    tool = ref.with_name("SystemLinkRunMain")
    assemble("names", NAMES)
    assemble("answers", ANSWERS)
    # Neither pattern list gives V1 a name, but a definition has it.
    Path("own.map").write_text("V1 {}; V2 { global: open; } V1; V3 {};")
    Path("answer.map").write_text("V1 {}; V2 {} V1;")
    run("ld.bfd", "-shared", "-soname", "answer.so", "--hash-style=both", "--version-script=answer.map", "-o", "answer.so", "answers.o")
    for flags in [[], ["-Bsymbolic"], ["-Bsymbolic-functions"]]:
        command = ["-shared", "-soname", "names.so", "--version-script=own.map", *flags, "names.o", "answer.so"]
        require("and 3 versions" in (text := run(tool, "names", *command)), text)
        if not flags:
            seen = []
            for link in [ref, "ld.bfd"]:
                run(link, *command, "-o", "names.so")
                # Only GNU ld has a symbol for each version.
                rows, hidden, records = versions("names.so")
                seen.append(([r for r in rows if "ABS" not in r], hidden, records))
            require(seen[0] == seen[1] and seen[0][1] == 1, seen)
    command = [*PIE, "--version-script=own.map", "names.o", "answer.so"]
    run(tool, "names", *command)
    run("ld.bfd", "-shared", "-soname", "extra.so", "--hash-style=both", "-o", "extra.so", "cells.o")
    for name, link in tools:
        run(link, *command, "-o", name)
        run(tool, "loads", name, "--with=answer.so", *command)
        p = subprocess.run([f"./{name}"], timeout=5, check=False)
        require(p.returncode == 42, (name, p))
    run(tools[0][1], *command, "--no-as-needed", "extra.so", "-o", "more")
    run(tool, "loads", "more", "--with=answer.so", "--with=extra.so", *command, failure="librar")


def directory(ref):
    """Startup functions, search paths, hash tables and packed relocations."""
    compile_c("hooks", HOOKS)
    for flags in [[], ["-z", "pack-relative-relocs"], ["-rpath", "/a:$ORIGIN", "--disable-new-dtags"], ["-rpath", "/a", "--hash-style=gnu"],
                  ["--hash-style=sysv", "-init=hook", "-fini=hook"]]:
        run(ref.with_name("SystemLinkRunMain"), "names", "-shared", *flags, "hooks.o")


def properties(ref):
    """GNU properties, which GNU ld merges in the same way."""
    files = {
        # Type, size and value: a stack request, no copies, processor features, instruction sets needed and used.
        "one": [(1, 8, 0x100000), (0xc0000002, 4, 3), (0xc0008002, 4, 3), (0xc0010002, 4, 1)],
        "two": [(1, 8, 0x200000), (2, 0, 0), (0xc0000002, 4, 1), (0xc0008002, 4, 5), (0xc0010002, 4, 6)],
        "features": [(0xc0000002, 4, 3)],
        "none": [],
    }
    for name, rows in files.items():
        body = "".join(f".long {k:#x}, {n}\n" + {0: "", 4: f".long {v}, 0\n", 8: f".quad {v}\n"}[n] for k, n, v in rows)
        note = f'.section .note.gnu.property,"a",@note\n.p2align 3\n.long 4, 2f-1f, 5\n.asciz "GNU"\n1: {body}2:\n' if rows else ""
        run("as", "-mx86-used-note=no", "-o", name+".o", "-", source=f".text\n.globl {name}\n{name}: ret\n{note}")
    for names in [["one", "two"], ["one", "two", "none"], ["one", "features"], ["two"], ["none"]]:
        command = ["-shared", *(n+".o" for n in names)]
        run(ref.with_name("SystemLinkRunMain"), "names", *command)
        seen = []
        for link in (ref, "ld.bfd"):
            run(link, *command, "-o", "noted.so")
            seen.append(re.findall("Properties: .*", run("readelf", "-nW", "noted.so")))
        require(seen[0] == seen[1] and bool(seen[0]) == (names != ["none"]), (names, seen))


def copies(ref, tools):
    """Library variables in a program at a fixed address."""
    compile_c("shared", SHARED)
    run("gcc", "-O1", "-fno-pie", "-fno-stack-protector", "-x", "c", "-c", "-o", "copies.o", "-", source=COPIES)
    for name, link in tools:
        run(link, "-shared", "-soname", "shared.so", "--hash-style=both", "shared.o", "-o", "shared.so")
        command = ["-rpath", "$ORIGIN", "--dynamic-linker", INTERP, "copies.o", "shared.so"]
        require("Checked 4 copies" in (text := run(ref.with_name("SystemLinkRunMain"), "copies", "--with=shared.so", *command)), text)
        run(ref, *command, "-o", "copies")
        p = subprocess.run(["./copies"], timeout=5, check=False)
        require(p.returncode == 42, (name, p))


# With libc, a startup and an exit function, and a copy of `v` in a program at a fixed address.
PROGRAM = """
#include <stdio.h>
#include <stdlib.h>
extern int v[3];
int get(void);
__attribute__((constructor)) static void first(void) { v[1] = 3; }
__attribute__((destructor)) static void last(void) { puts("bye"); }
static int compare(const void *a, const void *b) { return *(int *)a - *(int *)b; }
int main(void) {
    int q[3] = {3, 1, 2};
    qsort(q, 3, sizeof q[0], compare);
    printf("%d %d %d\\n", q[0], v[1], get());
    return 0;
}
"""


def suppliers(ref, tools):
    """Libraries that only supply thread-local variables."""
    compile_c("storage", "__thread int first = 3, second[4] = {1, 2}; __thread long zero[3]; __thread char last = 'x';")
    compile_c("other-storage", "__thread int first = 4, second[4] = {1, 2}; __thread long zero[3]; __thread char last = 'x';")
    command = ["-shared", "--hash-style=both", "storage.o"]
    for _, link in tools:
        run(link, *command, "-o", "storage.so")
        text = run(ref.with_name("SystemLinkRunMain"), "supply", "storage.so", *command)
        require("the same 4 " in text, text)
    run(tools[0][1], *command[:-1], "other-storage.o", "-o", "storage.so")
    run(ref.with_name("SystemLinkRunMain"), "supply", "storage.so", *command, failure="changed contents")


def pairs(ref, tools):
    """Programs of each linker beside the Lean linker's own, with the same libraries."""
    tool = ref.with_name("SystemLinkRunMain")
    # GNU ld would not publish other names of the copied variable.
    compile_c("single", "int v[3] = {1, 2, 3}; int get(void) { return v[0]; }")
    run("gcc", "-shared", "-Wl,-soname,shared.so,--hash-style=both", "single.o", "-o", "shared.so", "-nostdlib")
    for flag, link in [("-fPIE", "-pie"), ("-fno-pie", "-no-pie")]:
        run("gcc", "-O1", flag, "-x", "c", "-c", "-o", "program.o", "-", source=PROGRAM)
        for mode in ["now", "lazy"]:
            command = driver_arguments("gcc", link, f"-Wl,-z,{mode}", "program.o", "./shared.so", "-o", "program")
            at = command.index("-o")
            args = command[:at] + command[at+2:]
            for name, path in tools:
                run(path, *command)
                text = run(tool, "both", "program", "--with=shared.so", "--libc", *args)
                records = run(tool, "plt", "program", *args)
                require(("Checked 0" in records) == (name == "lld" or name == "lean"), (name, records))
                # The start files have a function in each array, too.
                require("1 copies, 4 startup" in text, (name, text))
    run(tools[0][1], *command, "--no-as-needed", "extra.so")
    run(tool, "both", "program", "--with=shared.so", "--with=extra.so", "--libc", *args, failure="librar")


# Every kind of instruction that takes an address from the GOT, by way of one or two of them.
OPERANDS = """
.globl _start
.weak maybe
_start:
    xor %eax,%eax
    test %eax,%eax
    cmove one@GOTPCREL(%rip),%r12
    cmovne two@GOTPCREL(%rip),%r12
    call *%r12
    mov %eax,%ebx
    test %eax,%eax
    cmove one@GOTPCREL(%rip),%r12
    cmovne two@GOTPCREL(%rip),%r12
    call *%r12
    add %eax,%ebx
    cmpq $0,maybe@GOTPCREL(%rip)
    jne 1f
    add $1,%ebx
1:  mov own@GOTPCREL(%rip),%rcx
    add (%rcx),%ebx
    mov one@GOTPCREL(%rip),%rcx
    cmp one@GOTPCREL(%rip),%rcx
    jne 2f
    call *two@GOTPCREL(%rip)
    add %eax,%ebx
2:  mov %ebx,%edi
    mov $60,%eax
    syscall
.data
own: .long 5
"""


def operands(ref, tools):
    """Conditional moves, comparisons and loads of addresses, and the code for lazy TLS descriptors."""
    tool = ref.with_name("SystemLinkRunMain")
    assemble("operands", OPERANDS)
    compile_c("pair", "int one(void) { return 10; } int two(void) { return 13; }")
    run("ld.bfd", "-shared", "-soname", "pair.so", "pair.o", "-o", "pair.so")
    command = [*PIE, "operands.o", "pair.so"]
    for name, link in tools:
        run(link, *command, "-o", name)
        p = subprocess.run([f"./{name}"], timeout=5, check=False)
        require(p.returncode == 42, (name, p))
        # Only the Lean linker leaves the load of its own variable's address.
        kept = 9 if link == ref else 8
        require(f"Checked {kept} loads from the GOT and {9-kept} " in (text := run(tool, "operands", name, *command)), (name, text))
    data = Path(tools[0][0]).read_bytes()
    code = data.index(b"\x4c\x0f\x44\x25")
    for at, bit in [(code+2, 1), (code+4, 8)]:
        bad = bytearray(data)
        # The opposite condition, or the entry of the other function.
        bad[at] ^= bit
        Path("operands-bad").write_bytes(bad)
        run(tool, "operands", "operands-bad", *command, failure="")
    source = "extern __thread int outer; int *get(void) { return &outer; }"
    run("gcc", "-O2", "-fPIC", "-mtls-dialect=gnu2", "-x", "c", "-c", "-o", "late.o", "-", source=source)
    command = ["-shared", "-z", "lazy", "--eh-frame-hdr", "late.o"]
    run("ld.bfd", *command, "-o", "late.so")
    require("TLS descriptors bind late" in (text := run(tool, "plt", "late.so", *command)), text)


# Startup functions, an imported one among them, variables and thread-local variables, some of them local.
OUTER = """
int inner(int);
int data[3] = {1, 2, 3};
int zeros[5];
__thread int counter = 4;
static __thread int state = START;
static __thread int other = 5;
void hook(void);
__attribute__((section(".init_array"), used)) static void (*const entry)(void) = hook;
__attribute__((constructor(101))) static void add(void) { state += 6; }
__attribute__((constructor(102))) static void twice(void) { state *= 6; }
__attribute__((destructor)) static void last(void) { other += 1; }
int outer(void) { return inner(state); }
int spare(void) { return other; }
"""
INNER = "int calls; void hook(void) { calls++; } int inner(int n) { return n+calls-1; }"
CLIENT = """
extern int data[3], zeros[5];
extern __thread int counter;
int outer(void), spare(void);
int main(void) { return outer()+data[1]+zeros[4]+counter+spare()-11; }
"""


def replacements(ref, tools):
    """Programs that each linker makes with libraries of its own, beside the Lean linker's."""
    tool = ref.with_name("SystemLinkRunMain")
    compile_c("inner", INNER)
    compile_c("outer", OUTER.replace("START", "1"))
    # Another exit function, another order, other contents of a variable, and another first value of a thread-local variable.
    wrong = {"callback": ("last(void) { other += 1", "final(void) { other += 2", "functions of their own"), "order": ("constructor(101)", "constructor(104)", "functions of their own"),
             "data": ("{1, 2, 3}", "{1, 2, 4}", ""), "thread": ("counter = 4", "counter = 6", "thread-local import"),
             "hidden": ("other = 5", "other = 6", "thread-local")}
    for name, (old, now, _) in wrong.items():
        compile_c("outer-"+name, OUTER.replace("START", "1").replace(old, now))

    def libraries_in(folder, link, outer="outer.o"):
        folder.mkdir(exist_ok=True)
        run(link, "-shared", "-soname", "inner.so", "--hash-style=both", "inner.o", "-o", folder/"inner.so")
        run(link, "-shared", "-soname", "outer.so", "--hash-style=both", "-rpath", "$ORIGIN", outer, folder/"inner.so", INTERP, "-o", folder/"outer.so")
        return [folder/"outer.so", folder/"inner.so"]

    own = libraries_in(Path("ours"), ref)
    for pie, link, copied in [("-fPIC", "-pie", 0), ("-fno-pie", "-no-pie", 2)]:
        run("gcc", "-O1", pie, "-x", "c", "-c", "-o", "client.o", "-", source=CLIENT)
        for name, path in tools:
            theirs = libraries_in(Path("of-"+name), path)

            def arguments(folder):
                command = driver_arguments("gcc", link, "-Wl,-rpath,$ORIGIN", f"-Wl,-rpath-link,{folder}", "client.o", f"{folder}/outer.so", "-o", f"{folder}/client")
                at = command.index("-o")
                return command, command[:at] + command[at+2:]

            command, _ = arguments(f"of-{name}")
            run(path, *command)
            p = subprocess.run([f"of-{name}/client"], timeout=5, check=False)
            require(p.returncode == 42, (name, p))
            _, args = arguments("ours")
            text = run(tool, "programs", f"of-{name}/client", *(f"--with={f}" for f in own), *(f"--against={f}" for f in theirs), *args)
            require("load 2 libraries" in text and f" {copied} copies" in text, (name, text))
            for bad, (_, _, reason) in wrong.items():
                others = libraries_in(Path("bad"), path, f"outer-{bad}.o")
                run(tool, "programs", f"of-{name}/client", *(f"--with={f}" for f in own), *(f"--against={f}" for f in others), *args, failure=reason or ("another variable" if copied else "other data"))


def hosts(ref):
    """Shared objects that leave a function and data to the program that opens them."""
    tool = ref.with_name("SystemLinkRunMain")
    weak = USE.replace("answer(long);", "answer(long) __attribute__((weak));").replace("return answer(count)", "return answer ? answer(count) : 42")
    code = {"app": HOST, "wrong": "long count=40; int answer=42; int main(void) {return 0;}", "less": "long count=40; int main(void) {return 0;}"}
    for name, source in code.items():
        run("gcc", "-O2", "-fPIE", "-pie", "-rdynamic", "-x", "c", "-o", name, "-", "-ldl", source=source)
    for name, source, flag in [("plt", USE, "-fplt"), ("got", USE, "-fno-plt"), ("weak", weak, "-fplt")]:
        run("gcc", "-O2", "-fPIC", flag, "-x", "c", "-c", "-o", name+".o", "-", source=source)
        command = ["-shared", "-soname", "use.so", name+".o"]
        n = 1 if name == "weak" else 2
        require(f"Left {n} names" in (text := run(tool, "opens", *command)), text)
        for host in code:
            # A weak name can stay without a definition, but data is not a function.
            ok = host == "app" or host == "less" and name == "weak"
            text = run(tool, "opens", f"--host={host}", *command, failure=None if ok else "incompatible host definition")
            require(not ok or f"Found {n} names" in text, text)
        run(ref, *command, "-o", "use.so")
        p = subprocess.run(["env", "LD_LIBRARY_PATH=.", "./app"], timeout=5, check=False)
        require(p.returncode == 42, (name, p))


def resolvers(ref, tools):
    """Indirect functions, whose resolvers the interpreter runs."""
    tool = ref.with_name("SystemLinkRunMain")
    compile_c("resolve", RESOLVE)
    assemble("begin", START.replace("wrapper", "answer"))

    def lines(*command, failure=None):
        rows = [r.split() for r in run(tool, "resolves", *command, failure=failure).splitlines()]
        # An answer is an address of code, which differs from the resolver's.
        require(all(r[2] != r[3] for r in rows), rows)
        return [r[0] for r in rows]

    shared = ["-shared", "-soname", "resolve.so", "resolve.o"]
    program = [*PIE, "begin.o"]
    # The library's word for `chosen` comes after `where`, and its own function last.
    for flags, count in [([], 2), (["-Bsymbolic"], 2)]:
        require(lines("1000", *flags, *shared) == ["eager"]*count, flags)
    require(lines("1000", *program, "resolve.o") == ["eager"]*2, "program")
    lines("2", *shared, failure="incomplete eager resolver")
    for name, link in tools:
        run(link, *shared, "--hash-style=both", "-o", "resolve.so")
        run(link, *program, "resolve.so", "-o", name)
        p = subprocess.run([f"./{name}"], timeout=5, check=False)
        # Only GNU ld and ours put `chosen` after all plain data. The others have `flag` later.
        require(p.returncode == 42 or p.returncode == 4 and name not in ("bfd", "lean"), (name, p))
        require(lines("1000", "--with=resolve.so", *program, "resolve.so") == ["eager"]*2, name)
        text = run(tool, "both", name, "--with=resolve.so", "--resolvers=1000", *program, "resolve.so")
        require("2 resolvers" in text, (name, text))
        run(link, *program, "resolve.o", "-o", name)
        text = run(tool, "both", name, "--resolvers=1000", *program, "resolve.o")
        require("2 resolvers" in text, (name, text))
    # A call to `chosen` itself waits, unless the loader binds everything at the start.
    assemble("begin", START.replace("wrapper", "chosen"))
    for mode, last in [("lazy", "lazy"), ("now", "eager")]:
        got = lines("1000", "--with=resolve.so", "-z", mode, *program, "resolve.so")
        require(last in got and ("lazy" in got) == (mode == "lazy"), got)
    run("gcc", "-O2", "-fPIE", "-pie", "-rdynamic", "-x", "c", "-o", "indirect", "-", "-ldl", source=INDIRECT)
    command = ["-shared", "-soname", "use.so", "plt.o"]
    require("Found 2" in run(tool, "opens", "--indirect", "--host=indirect", *command), "indirect host")
    require("Left 2" in run(tool, "opens", "--indirect", *command), "no host")
    run(tool, "opens", "--indirect", "--host=wrong", *command, failure="incompatible host definition")
    run(ref, *command, "-o", "use.so")
    p = subprocess.run(["env", "LD_LIBRARY_PATH=.", "./indirect"], timeout=5, check=False)
    require(p.returncode == 42, p)


def test(ref, tools):
    assemble("start", START)
    assemble("indirect", START.replace("wrapper@PLT", "*wrapper@GOTPCREL(%rip)"))
    assemble("wrap", WRAP)
    compile_c("cells", "long cells[] = {1, 1};")
    names(ref, tools)
    directory(ref)
    properties(ref)
    copies(ref, tools)
    pairs(ref, tools)
    operands(ref, tools)
    replacements(ref, tools)
    suppliers(ref, tools)
    hosts(ref)
    resolvers(ref, tools)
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
    # All calls go straight to one function, by way of the PLT and the GOT.
    assemble("leaf", START.replace("call wrapper@PLT", "call answer@PLT\n    call *answer@GOTPCREL(%rip)"))
    for name, value in [("plain", 42), ("other", 43)]:
        assemble(name, LOOP.replace("mov $COUNT", "mov $1").replace("$42", f"${value}"))
    own, command = build(ref, Path("own-leaf"), "plain.o", "leaf.o")
    for tag, tool in tools:
        other, _ = build(tool, Path(tag+"-leaf"), "plain.o", "leaf.o")
        both(own, ["--leaf", *command], other)
    other, _ = build(tools[0][1], Path("other-leaf"), "other.o", "leaf.o")
    both(own, ["--leaf", *command], other, failure="selected functions differ")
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
