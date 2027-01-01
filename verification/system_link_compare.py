"""Compare the files of GNU ld, LLD and Bald with the plan of the Lean linker.

Every linker gets the exact command of the compiler driver. A file with one
wrong reference, although still well formed, has to be rejected.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
from pathlib import Path
import re
import shlex
import shutil
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_unwind import records
from link_reference_tools import refuse_copies, require, run, symbols
from system_link import Bench, OLD, compile_all, programs

LIBRARY = """
#include <math.h>
#include <stdlib.h>
extern char **environ;
double (*saved)(double) = sqrt;
char ***where(void) { return &environ; }
int own(int n) { return abs(n)+1; }
static int hidden(int n) { return own(n)*2; }
int (*table[])(int) = {own, hidden};
double both(double x) { return sqrt(x)+cbrt(x)+saved(x)+hidden(3); }
"""
CALLER = """
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    char *text = strdup(argv[0]);
    size_t n = strlen(text);
    free(text);
    return n == 0;
}
"""

THREAD = """
OWN __thread int own = 5, table[4] = {1, 2};
static __thread long count, rest[3];
extern __thread OTHER int errno_like;
int *first(int n) { return &table[n]; }
long bump(void) { rest[1]++; return ++count + own + rest[1]; }
int *outside(void) { return &errno_like; }
"""
OUTSIDE = "__thread int filler[3] = {1}, errno_like = 7, wrong = 8;"
USER = """
int *first(int); long bump(void); int *outside(void);
int main(void) { return *first(1) == 2 && bump() == 7 && bump() == 9 && *outside() == 7 ? 0 : 1; }
"""


STARTS = """
.globl _start, word, space, fixed
.text
_start: mov word(%rip), %rax
 mov space(%rip), %rbx
 mov fixed(%rip), %rcx
 jmp _start
.data
word: .quad fixed
.bss
space: .skip 16
.section .fixed, "aw", @progbits
fixed: .quad 7
.section .debug_str, "", @progbits
.fill 4096, 1, 65
.section .note.GNU-stack, "", @progbits
"""

ENDS = """
.globl main
.text
main:
 nopl 42(%rax, %rax)
 leaq 0(%rip), %rcx
 .reloc .-4, R_X86_64_PC32, .rodata.cst4
 movl -4(%rcx), %eax
 subl $0x3020100, %eax
 ret
.section .rodata.cst4, "aM", @progbits, 4
.long 0x3020100
"""

COMPACT = """
#include <cstdio>
#include <vector>
struct A { virtual ~A() {} virtual int f() { return 1; } };
struct B : A { int f() override { return 40; } };
static int table[] = {1, 2, 3}, *last = table+2;
int main() {
    std::vector<A *> v{new A, new B};
    int n = *last-2;
    for (A *a : v) n += a->f();
    try { if (n == 42) throw 3; } catch (int e) { std::printf("%d %d\\n", n, e); }
    for (A *a : v) delete a;
}
"""

# Rust makes tables of the distances from the table to merged strings.
DISTANCES = """
.section .rodata.str1.1,"aMS",@progbits,1
.Lone: .string "one"
.Ltwo: .string "two"
.section .rodata,"a",@progbits
.balign 4
table: .long .Lone-table, .Ltwo-table
.text
.globl main
main:
  lea table(%rip),%rdx
  movslq 4(%rdx),%rax
  cmpb $'t',(%rdx,%rax)
  setne %al
  movzbl %al,%eax
  ret
.section .note.GNU-stack,"",@progbits
"""

# Two unwind records for one address, as subsection 0 is empty. LLD makes room for both in the search
# table, and then keeps only the first.
EMPTY = """
.section .text.main,"ax",@progbits
.subsection 1
.globl main
.type main,@function
main: .cfi_startproc
  xor %eax,%eax
  ret
.cfi_endproc
.size main,.-main
.subsection 0
nothing: .cfi_startproc
.cfi_endproc
.section .note.GNU-stack,"",@progbits
"""

# Four functions with two bodies. Clang marks those whose address is used.
FOLD = """
int printf(const char *, ...);
#define N __attribute__((noinline))
N int one(int n) { return printf("%d\\n", n)+3; }
N int two(int n) { return printf("%d\\n", n)+3; }
N int three(int n) { return one(n)*5+n; }
N int four(int n) { return two(n)*5+n; }
int (*volatile left)(int) = LEFT, (*volatile right)(int) = RIGHT;
int main(void) { return left(1)+right(1)+three(1)+four(1) != 5+5+26+26; }
"""

# Sections that no code refers to, and one that it finds by its boundaries.
KEPT = """
#include <stdint.h>
#define KEEP(s) __attribute__((used, retain, section(s)))
KEEP(".keep.text") static int code(int n) { return n*0x1234567; }
KEEP(".keep.data") static int (*volatile pointer)(int) = code;
KEEP(".keep.rodata") static const char text[] = "nothing refers to this";
__attribute__((used, section(".note.test"), aligned(4))) static const int note[] = {4, 4, 1, 0x74736554, 0x12345678};
#define ROW(n) __attribute__((used, retain, section("rows"))) static int row##n = n;
ROW(100) ROW(20) ROW(3)
extern int __start_rows[], __stop_rows[];
extern char etext[], edata[], end[], __bss_start[], __executable_start[];
int zero[5], full[] = {1, 2};
int main(void) {
    int n = 0;
    for (int *p = __start_rows; p < __stop_rows; p++) n += *p;
    if ((char *)main >= etext || (char *)(full+2) > edata || (char *)zero < __bss_start || (char *)(zero+5) > end) return 1;
    return n+zero[2]+full[0] != 124 || *(int *)__executable_start != 0x464c457f;
}
"""


def segments(data):
    start, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    return [start+56*i for i in range(count)]


def address(data, name):
    """The address of a section, and its position in the file."""
    table, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    strings, = struct.unpack_from("<Q", data, table+64*names+24)
    for p in range(table, table+64*count, 64):
        at = strings+struct.unpack_from("<I", data, p)[0]
        if data[at:data.index(0, at)] == name.encode():
            return struct.unpack_from("<QQ", data, p+16)
    raise AssertionError(name)


def calls(data, code):
    """Positions in main of calls to PLT entries."""
    low, off = address(data, ".text")
    names = [n for n in (".plt.sec", ".plt", ".iplt") if n in sections(data)]
    ranges = [(address(data, n)[0], sections(data)[n][1]) for n in names]
    at = data.index(code, off)
    found = []
    for p in range(at, at+300):
        if data[p] == 0xe8:
            target = low+p-off+5+struct.unpack_from("<i", data, p+1)[0]
            if any(a <= target < a+n for a, n in ranges):
                found.append((p+1, target))
    return found


def data_offset(data, code):
    """How far the code is from the start of .text."""
    return data.index(code)-address(data, ".text")[1]


def damages(bench, check, where):
    [obj] = compile_all("gcc", [CALLER], ["-O0", "-fPIE"], where)
    pos, _ = sections(Path(obj).read_bytes())[".text"]
    code = Path(obj).read_bytes()[pos:pos+12]
    for who in ("gnu", "lld", "bald", "reference"):
        out = where/who
        args = bench.argv("gcc", obj, "-Wl,-z,lazy,-rpath,/first", "-o", str(out))
        run(bench.linkers[who], *args)
        check(out, args)
        good = out.read_bytes()
        copies, reasons = [], []

        def reject(change, reason, name):
            data = bytearray(good)
            change(data)
            require(data != good, (who, name, "no damage"))
            copies.append(data)
            reasons.append(reason)

        def redirect(data):
            (first, a), (_, b) = calls(good, code)[:2]
            require(a != b, "expected two functions")
            old, = struct.unpack_from("<i", good, first)
            struct.pack_into("<i", data, first, old+b-a)
        reject(redirect, "reference to `strdup' differs", "call")

        def opcode(data):
            data[data.index(code)+1] ^= 1
        reject(opcode, "changed caller instructions", "code")

        def slot(data):
            at = sections(good)[".got.plt"][0]+24
            data[at] ^= 1
        reject(slot, "PLT resolver path differs", "slot")

        def swap(data):
            at = sections(good)[".rela.plt"][0]
            a, b = good[at+8:at+16], good[at+32:at+40]
            data[at+8:at+16], data[at+32:at+40] = b, a
        reject(swap, "differs", "relocation")

        def writable(data):
            for p in segments(good):
                if struct.unpack_from("<II", good, p) == (1, 5):
                    data[p+4] |= 2
        reject(writable, "unmapped or writable code", "permission")

        rows = {pc: (key, fde) for pc, key, fde in records(good)}
        main = address(good, ".text")[0]+data_offset(good, code)
        key, fde = rows[main]

        def range_(data):
            data[fde+12] ^= 1
        reject(range_, "different frame record", "frame size")

        def rule(data):
            data[fde+17] ^= 1
        reject(rule, "different frame record", "frame instruction")

        def table(data):
            data[key+4] ^= 4
        reject(table, "unwind information", "search table")

        def path(data):
            at = good.index(b"/first\0")
            data[at+1] ^= 1
        reject(path, "dynamic search paths differ", "path")
        refuse_copies(check.tool, out, good, copies, args, reasons)
        check(out, [*args, "-rpath", "/second"], failure="dynamic search paths differ")


def libraries(bench, check, where):
    [plain] = compile_all("gcc", [LIBRARY], ["-O2", "-fPIC"], where)
    direct = str(where/"direct.o")
    run("gcc", "-O2", "-fPIC", "-fno-plt", "-c", str(where/"s0.c"), "-o", direct)
    for obj in (plain, direct):
        for flags in ([], ["-Wl,-Bsymbolic"], ["-Wl,-z,now"]):
            for who in bench.linkers:
                out = where/f"{who}.so"
                args = bench.argv("gcc", "-shared", obj, "-lm", *flags, "-o", str(out))
                run(bench.linkers[who], *args)
                check(out, args)
                if flags == ["-Wl,-Bsymbolic"]:
                    check(out, [a for a in args if a != "-Bsymbolic"], failure="symbolic binding differs")


OPERANDS = """
.section .note.GNU-stack,"",@progbits
.data
value: .long 7
.globl shown
shown: .long 9
.text
one: ret
.globl main
main:
  push %r12
  mov value@GOTPCREL(%rip),%r12
  mov value@GOTPCREL(%rip),%rcx
  cmp value@GOTPCREL(%rip),%r12
  jne 1f
  xor shown@GOTPCREL(%rip),%r12
  sub shown@GOTPCREL(%rip),%rcx
  test value@GOTPCREL(%rip),%rcx
  # The older relocation, for a load and a call. An AVX-512 instruction also starts with 0x62.
  test $0x62,%al
  xchg %ax,%ax
  .byte 0x4c,0x8b,0x05
  .reloc .,R_X86_64_GOTPCREL,shown-4
  .long 0
  .byte 0xff,0x15
  .reloc .,R_X86_64_GOTPCREL,one-4
  .long 0
  mov (%r8),%eax
  sub $9,%eax
  # The second name in the table, whose addend is a place in the table.
  lea names(%rip),%rdx
  movslq 4(%rdx),%rcx
  cmpb $'b',(%rcx,%rdx)
  jne 1f
  pop %r12
  ret
1: ud2
.section .rodata.names,"a"
names: .long first-names, second-names
.section .rodata.str1.1,"aMS",@progbits,1
first: .string "a"
second: .string "b"
"""


def operands(bench, check, where):
    """Instructions that linkers change if they know the address."""
    obj = where/"operands.o"
    run("as", "-o", str(obj), source=OPERANDS)
    for kind in ("-pie", "-no-pie"):
        for who, linker in bench.linkers.items():
            out = where/(who+kind)
            args = bench.argv("gcc", kind, str(obj), "-o", str(out))
            run(linker, *args)
            run(out)
            check(out, args)
            # Any change to an opcode, a register or a prefix is one of meaning.
            good = out.read_bytes()
            start = good.index(b"\x41\x54", sections(good)[".text"][0])+2
            stop = good.index(b"\x41\x8b\x00\x83", start)
            copies = []
            for spot in range(start, stop):
                data = bytearray(good)
                data[spot] ^= 8
                copies.append(data)
            refuse_copies(check.tool, out, good, copies, args)


def tables(bench, check, where):
    obj = where/"table.o"
    run("as", "-o", str(obj), source=DISTANCES)
    for who, linker in bench.linkers.items():
        out = where/who
        args = bench.argv("gcc", str(obj), "-o", str(out))
        run(linker, *args)
        run(out)
        check(out, args)
        bad = bytearray(out.read_bytes())
        table = next(p for p in range(0, len(bad), 4) if distances(bad, p))
        bad[table+4] ^= 1
        (where/"bad").write_bytes(bad)
        check(where/"bad", args, failure="reference to `.Ltwo' differs")


def folds(bench, check, clang, where):
    flags = ["-O2", "-ffunction-sections", "-fPIE", "-c"]
    source = where/"fold.c"
    source.write_text(FOLD)
    plain, taken = where/"plain.o", where/"taken.o"
    run(clang, *flags, "-DLEFT=three", "-DRIGHT=three", str(source), "-o", str(plain))
    run(clang, *flags, "-DLEFT=one", "-DRIGHT=two", str(source), "-o", str(taken))
    for who in ("lld", "bald"):
        for obj in (plain, taken):
            for mode in ("safe", "all"):
                out = where/f"{who}-{obj.stem}-{mode}"
                args = bench.argv("gcc", "-pie", str(obj), "-Wl,--icf="+mode, "-o", str(out))
                run(bench.linkers[who], *args)
                check(out, args)
                table = symbols(str(out))
                same = table["one"][0] == table["two"][0]
                require(same == (obj == plain or mode == "all"), (who, obj, mode, "unexpected folding"))
                if same:
                    # The same file is wrong for a command that does not ask for this.
                    check(out, [a for a in args if not a.startswith("--icf")], failure="sections overlap")
                    if mode == "all":
                        check(out, [*args, "--keep-unique=one", "--keep-unique=two"], failure="shares its address")
                    if obj == taken:
                        check(out, [*args, "--icf=safe"], failure="shares its address")


def spare(bench, check, clang, where):
    """Functions that have to be kept although nothing refers to them, and that --icf can still fold."""
    source, obj = where/"spare.c", where/"spare.o"
    source.write_text("".join(f"__attribute__((used, retain)) static int {n}(int n) {{ return n*0x1234567; }}\n" for n in ("one", "two"))
                      + "int main(void) { return 0; }\n")
    run(clang, "-O2", "-ffunction-sections", "-fPIE", "-c", str(source), "-o", str(obj))
    for who in ("lld", "bald"):
        args = bench.argv("gcc", "-pie", str(obj), "-Wl,--gc-sections,--icf=all", "-o", str(where/who))
        run(bench.linkers[who], *args)
        table = symbols(str(where/who))
        require(table["one"][0] == table["two"][0], (who, "expected one function"))
        check(where/who, args)
        check(where/who, [a for a in args if a != "--icf=all"], failure="has to be kept, but is not in the file")
        good = (where/who).read_bytes()
        bad = bytearray(good)
        bad[good.index((0x1234567).to_bytes(4, "little"))] ^= 1
        refuse_copies(check.tool, where/who, good, [bad], args, ["has to be kept, but is not in the file"])


def kept(bench, check, clang, where):
    source, obj = where/"kept.c", where/"kept.o"
    source.write_text(KEPT)
    run(clang, "-O2", "-fPIE", "-c", str(source), "-o", str(obj))
    for who, linker in bench.linkers.items():
        out = where/who
        args = bench.argv("gcc", "-pie", str(obj), "-Wl,--gc-sections", "-o", str(out))
        run(linker, *args)
        run(out)
        check(out, args)
        good = out.read_bytes()
        rows = good.index(struct.pack("<3i", 100, 20, 3))
        spots = {
            good.index((0x1234567).to_bytes(4, "little")): "(.keep.text) has to be kept",
            good.index(b"nothing refers to this"): "(.keep.rodata) has to be kept",
            good.index(b"Test\x78\x56\x34\x12"): "(.note.test) has to be kept",
            rows+5: "(rows): changed contents"}
        copies = []
        for spot in spots:
            bad = bytearray(good)
            bad[spot] ^= 1
            copies.append(bad)
        refuse_copies(check.tool, out, good, copies, args, list(spots.values()))


def empty(bench, check, clang, where):
    (where/"empty.s").write_text(EMPTY)
    run(clang, "-c", str(where/"empty.s"), "-o", str(where/"empty.o"))
    args = bench.argv("gcc", "-pie", str(where/"empty.o"), "-o", str(where/"lld"))
    run(bench.linkers["lld"], *args)
    check(where/"lld", ["--flavor=ld.lld", *args])
    good = (where/"lld").read_bytes()
    header, = [p for p in range(64, 64+56*struct.unpack_from("<H", good, 56)[0], 56) if struct.unpack_from("<I", good, p)[0] == 0x6474e550]
    table, size = (struct.unpack_from("<Q", good, header+at)[0] for at in (8, 32))
    count, = struct.unpack_from("<I", good, table+8)
    # Room for one row less than the count, and a count that includes the space behind the rows.
    changes = [(header+32, "<Q", 4+8*count, "missing frame")]
    if size > 12+8*count:  # LLD 23 leaves no space.
        changes.append((table+8, "<I", (size-12)//8, "unsorted search table"))
    copies = []
    for at, form, value, _ in changes:
        bad = bytearray(good)
        struct.pack_into(form, bad, at, value)
        copies.append(bad)
    refuse_copies(check.tool, where/"lld", good, copies, ["--flavor=ld.lld", *args], [change[3] for change in changes])


def members(bench, check, where):
    """Check the one-pass order at runtime and both planners against the comparison."""
    def compile_(name, code):
        run("gcc", "-O1", "-fno-pie", "-c", "-xc", "-", "-o", str(where/f"{name}.o"), source="extern int seen[], count;\n"+code)
    start = "__attribute__((constructor)) static void run_%s(void) { seen[count++] = %d; }\n"
    order = "int seen[4], count; int two(void);\n"+start % ("main", 1)
    compile_("main", order+"""int printf(const char *, ...);
int main(void) { for (int i = 0; i < count; i++) printf("%d", seen[i]); return !two(); }""")
    for shared in (False, True):
        # A competing weak name requires reference order even in the unordered planner.
        weak = "__attribute__((weak)) int common(void) { return 7; }\n" if shared else ""
        compile_("one", weak+start % ("one", 3)+"int one(void) { return 5; }")
        compile_("two", weak+start % ("two", 2)+"int one(void); int two(void) { return one(); }")
        archive = where/f"lib{shared}.a"
        run("ar", "rcs", str(archive), *(str(where/f"{n}.o") for n in ("one", "two")))
        # The one-pass planner follows main -> two -> one for every tie.
        wanted = "123"
        for who in ("lld", "bald"):
            args = bench.argv("gcc", "-no-pie", str(where/"main.o"), str(archive), "-o", str(where/who))
            driver = where/f"{who}-{shared}"
            driver.mkdir()
            (driver/"ld.lld").symlink_to(shutil.which(bench.linkers[who]) or bench.linkers[who])
            run(driver/"ld.lld", *args)
            actual = run(where/who)
            require(actual == wanted, (who, shared, "constructor order", actual, "expected", wanted))
            flavor = ["--flavor=ld.lld", *args]
            check(where/who, flavor)
            good = (where/who).read_bytes()
            (_, at), size = address(good, ".init_array"), sections(good)[".init_array"][1]
            words = [good[p:p+8] for p in range(at, at+size, 8)]
            require(len(words) == 4, (who, "expected the array of the startup files and three constructors"))
            named = dict(zip(wanted, words[1:]))
            copies = {}
            for digits in ("123", "132", "213", "231", "312", "321"):
                bad = bytearray(good)
                bad[at+8:at+32] = b"".join(named[d] for d in digits)
                copies[digits] = bad
            # Exercise the separate unordered planner's allowed order too.
            # Only large queues use it, so construct that image here.
            allowed = {"123"} if shared else {"123", "132"}
            for digits in allowed:
                (where/"other").write_bytes(copies.pop(digits))
                check(where/"other", flavor)
            refuse_copies(check.tool, where/who, good, list(copies.values()), flavor)


def mixed(bench, check, where):
    """A table with read-only and writable pieces, which LLD joins by name."""
    objects = [where/"main.o"]
    run("gcc", "-O1", "-fPIE", "-c", "-xc", "-", "-o", str(objects[0]), source="""
#include <stdio.h>
extern int __start_table[], __stop_table[];
int main(void) { for (int *p = __start_table; p < __stop_table; p++) printf("%d ", *p); return 0; }""")
    for name, flags, words in (("none", "a", ""), ("read", "a", ".long 1"), ("write", "aw", ".long 2, 3"), ("last", "a", ".long 4")):
        objects.append(where/f"{name}.o")
        run("as", "-o", str(objects[-1]), source=f'.section table, "{flags}", @progbits\n{words}\n.section .note.GNU-stack, "", @progbits\n')
    for who in ("lld", "bald"):
        args = bench.argv("gcc", "-pie", *map(str, objects), "-o", str(where/who))
        (where/f"{who}-bin").mkdir()
        driver = where/f"{who}-bin"/"ld.lld"
        driver.symlink_to(shutil.which(bench.linkers[who]) or bench.linkers[who])
        run(driver, *args)
        require(run(where/who) == "1 2 3 4 ", (who, "another table"))
        flavor = ["--flavor=ld.lld", *args]
        check(where/who, flavor)
        good = (where/who).read_bytes()
        table = good.index(struct.pack("<4i", 1, 2, 3, 4))
        copies = []
        for words in ((4, 2, 3, 1), (2, 3, 1, 4), (1, 2, 3, 5)):
            bad = bytearray(good)
            struct.pack_into("<4i", bad, table, *words)
            copies.append(bad)
        refuse_copies(check.tool, where/who, good, copies, flavor)


def ends(bench, check, where):
    """The end of a merged constant, where Rust stops a loop."""
    objects = []
    for name, source in (("main", ENDS), ("more", '.section .rodata.cst4, "aM", @progbits, 4\n.long 7, 8, 0x3020100, 9\n')):
        objects.append(str(where/f"{name}.o"))
        run("as", "-o", objects[-1], source=source+'.section .note.GNU-stack, "", @progbits\n')
    for who, linker in bench.linkers.items():
        args = bench.argv("gcc", "-pie", *reversed(objects), "-o", str(where/who))
        run(linker, *args)
        run(where/who)
        check(where/who, args)
        good = (where/who).read_bytes()
        _, text = address(good, ".text")
        spot = good.index(b"\x48\x8d\x0d", good.index(b"\x0f\x1f\x44\x00\x2a", text))+3
        copies = []
        for delta in (-4, -1, 1, 4):
            bad = bytearray(good)
            struct.pack_into("<i", bad, spot, struct.unpack_from("<i", good, spot)[0]+delta)
            copies.append(bad)
        refuse_copies(check.tool, where/who, good, copies, args, ["reference to `.rodata.cst4' differs"]*len(copies))


def wrapped(bench, check, where):
    """Whether --wrap reaches references in the file that defines the name. It does in LLD, but not in GNU ld."""
    objects = []
    for name, source in (("inner", "int f(int x) { return x+1; } int g(int x) { return f(x)*2; } int (*p)(int) = f;"),
                         ("outer", """int printf(const char *, ...); int f(int), g(int), __real_f(int); extern int (*p)(int);
                                      int __wrap_f(int x) { return 100+__real_f(x); }
                                      int main(void) { printf("%d %d %d", f(1), g(1), p(1)); return 0; }""")):
        objects.append(str(where/f"{name}.o"))
        run("gcc", "-O1", "-fno-inline", "-fno-ipa-cp", "-fPIC", "-c", "-xc", "-", "-o", objects[-1], source=source)
    (where/"ld.lld").symlink_to(bench.linkers["bald"])
    linkers = {**bench.linkers, "bald": where/"ld.lld"}
    flavors = {"gnu": [], "reference": [], "lld": ["--flavor=ld.lld"], "bald": ["--flavor=ld.lld"]}
    args = {who: bench.argv("gcc", "-pie", *objects, "-Wl,--wrap=f", "-o", str(where/who)) for who in linkers}
    for who, linker in linkers.items():
        run(linker, *args[who])
        require(run(where/who) == ("102 204 102" if flavors[who] else "102 4 2"), (who, "another function"))
        check(where/who, [*flavors[who], *args[who]])
        check(where/who, [*([] if flavors[who] else ["--flavor=ld.lld"]), *args[who]], failure="two addresses")
    ours = where/"ours"
    run(bench.linkers["reference"], "--flavor=ld.lld", *[a if a != str(where/"reference") else str(ours) for a in args["reference"]])
    require(run(ours) == "102 204 102", "our own linker in LLD's mode")


def renamed(bench, where):
    """What one entry keeps when --wrap gives two references of a file one name: strong wins, and so does the stricter visibility.
    In LLD the renamed reference has no visibility of its own. All linkers of a kind agree."""
    for name in ("ld.lld", "ld.bfd"):
        (where/name).symlink_to(bench.linkers["bald"])
    kinds = {"gnu": [[bench.linkers["gnu"]], [bench.linkers["reference"]], [where/"ld.bfd"]],
             "lld": [[bench.linkers["lld"]], [bench.linkers["reference"], "--flavor=ld.lld"], [where/"ld.lld"]]}

    def assemble(name, code):
        run("as", "-", "-o", str(where/name), source=code+"\n")
        return str(where/name)
    definition = assemble("definition.o", ".globl __wrap_f\n__wrap_f: ret")

    def accepted(kind, *args):
        """Whether these linkers all make the file, or all miss a symbol."""
        seen = []
        for linker in kinds[kind]:
            p = subprocess.run([*linker, *args, "-o", str(where/"out")], capture_output=True, text=True)
            require(p.returncode == 0 or re.search("undefined|unresolved", p.stderr), (linker, args, p.stderr))
            seen.append((p.returncode == 0, run("readelf", "--dyn-syms", "-W", str(where/"out")) if p.returncode == 0 else ""))
        return seen

    use = ".globl _start\n_start: mov ${}, %eax\n mov ${}, %ebx\n"
    for first, last in (("f", "__wrap_f"), ("__wrap_f", "f")):
        for weak in ((), (first,), (last,), (first, last)):
            # The symbols have the order in which the code names them.
            o = assemble("weak.o", use.format(first, last)+"".join(f".weak {n}\n" for n in weak))
            for kind in kinds:
                got = [ok for ok, _ in accepted(kind, "-static", "--wrap=f", o)]
                require(got == [len(weak) == 2]*3, ("a missing function", kind, first, weak, got))
    # A weak definition stays weak next to a strong reference.
    weak = assemble("weak.o", ".weak __wrap_f\n__wrap_f: ret\n"+use.format("f", "__wrap_f"))
    strong = assemble("strong.o", ".globl __wrap_f\n__wrap_f: ret\n ret")
    for kind in kinds:
        require([ok for ok, _ in accepted(kind, "-static", "--wrap=f", weak, strong)] == [True]*3, ("a weak definition", kind))

    rank = {"": 0, "protected": 1, "hidden": 2, "internal": 3}
    for (one, two), swap in itertools.product(itertools.product(rank, rank), (False, True)):
        rows = [f".globl {n}\n"+(f".{v} {n}\n" if v else "") for n, v in (("f", one), ("__wrap_f", two))]
        code = [" mov f@GOTPCREL(%rip), %rax\n", " mov __wrap_f@GOTPCREL(%rip), %rbx\n"]
        o = assemble("seen.o", "".join(code[::-1] if swap else code)+"".join(rows))
        for kind in kinds:
            limit = max(rank[one], rank[two]) if kind == "gnu" else rank[two]
            for (ok, table), linker in zip(accepted(kind, "-shared", "--wrap=f", o, definition), kinds[kind]):
                row = re.search(r"(DEFAULT|PROTECTED) +\d+ __wrap_f", table)
                require(ok and (row and row[1]) == ["DEFAULT", "PROTECTED", None, None][limit], (linker, one, two, swap, table))


def followers(bench, check, where):
    """A table with SHF_LINK_ORDER has the order of the functions that its pieces belong to, as XRay's index does."""
    objects = [str(where/"main.o")]
    # Only the table leads to the last one.
    names = "one", "two", "three", "four"
    run("gcc", "-O1", "-fPIE", "-c", "-xc", "-", "-o", objects[0], source="""
#include <stdio.h>
extern long __start_index[], __stop_index[], __start_where[], __stop_where[];
int one(void), two(void), three(void);
int main(void) { for (long *p = __start_index; p < __stop_index; p++) printf("%ld ", *p); return one()+two()+three() != 6 || __stop_where-__start_where < 3; }""")
    for i, name in enumerate(names, 1):
        objects.append(str(where/f"{name}.o"))
        part = ".text.hot."+name if i == 3 else ".text."+name
        run("as", "-o", objects[-1], source=f"""
.section {part}, "ax", @progbits
.globl {name}
{name}: mov ${i}, %eax
 ret
.section index, "ao", @progbits, {part}
.quad {i}
.section where, "ao", @progbits, {part}
.quad {name}-.
.section .note.GNU-stack, "", @progbits
""")
    (where/"order").write_text("three\ntwo\n")
    for who in ("gnu", "lld", "bald"):
        (where/f"{who}-bin").mkdir()
        driver = where/f"{who}-bin"/("ld.bfd" if who == "gnu" else "ld.lld")
        driver.symlink_to(shutil.which(bench.linkers[who]) or bench.linkers[who])
        orders = [[], ["-Wl,--symbol-ordering-file="+str(where/"order")]]
        for ordered in orders[:1] if who == "gnu" else orders:
            out = where/f"{who}{len(ordered)}"
            args = bench.argv("gcc", "-pie", *objects, *ordered, "-o", str(out))
            run(driver, *args)
            places = symbols(str(out))
            wanted = [i for _, i in sorted((places[n][0], i) for i, n in enumerate(names, 1))]
            require((wanted != [1, 2, 3, 4] or who != "gnu" and not ordered) and run(out) == "".join(f"{i} " for i in wanted), (who, wanted))
            flavor = [*([] if who == "gnu" else ["--flavor=ld.lld"]), *args]
            check(out, flavor)
            good = out.read_bytes()
            table = good.index(struct.pack("<4q", *wanted))
            copies = []
            for other in itertools.permutations(range(1, 5)):
                if list(other) != wanted:
                    bad = bytearray(good)
                    struct.pack_into("<4q", bad, table, *other)
                    copies.append(bad)
            refuse_copies(check.tool, out, good, copies, flavor, ["(index): changed contents"]*len(copies))


def coincidence(bench, check, where):
    """A distance can lead to the operand of a call, which looks like a jump if its first byte is 0xe9."""
    obj = where/"coincidence.o"
    run("as", "-o", str(obj), source="""
.globl main, far
.text
main: lea table(%rip), %rax
 xor %eax, %eax
 ret
.section .text.caller, "ax", @progbits
caller: call far
 ret
.skip 0xe8, 0xcc
far: ret
.section .rodata.table, "a", @progbits
table: .long caller+1-., caller-.
.section .note.GNU-stack, "", @progbits
""")
    for who, linker in bench.linkers.items():
        args = bench.argv("gcc", "-pie", str(obj), "-o", str(where/who))
        run(linker, *args)
        good = (where/who).read_bytes()
        call = good.index(b"\xe8\xe9\0\0\0\xc3")
        check(where/who, args)
        copies = []
        for spot in (call, call+1, call+5):
            bad = bytearray(good)
            bad[spot] ^= 1
            copies.append(bad)
        refuse_copies(check.tool, where/who, good, copies, args)


def loader(bench, check, where):
    """No interpreter, weak names, `-z retpolineplt`, sizes that the loader fills in, and scripts in place of libraries."""
    drivers = {}
    for who in ("gnu", "lld", "bald", "bald-gnu"):
        (where/f"{who}-bin").mkdir()
        drivers[who] = where/f"{who}-bin"/("ld.bfd" if who in ("gnu", "bald-gnu") else "ld.lld")
        drivers[who].symlink_to(shutil.which(bench.linkers[who.split("-")[0]]) or bench.linkers[who.split("-")[0]])

    def flavor(who):
        return ["--flavor=ld.lld"] if who in ("lld", "bald") else []

    def compile_(name, code, cc="gcc"):
        obj = str(where/f"{name}.o")
        if cc == "as":
            run("as", "-o", obj, source=code+'\n.section .note.GNU-stack, "", @progbits\n')
        else:
            run(cc, "-O1", "-fPIE", "-c", "-xc", "-", "-o", obj, source=code)
        return obj
    # GNU ld names a loader that Linux does not have.
    bare = compile_("bare", ".globl _start\n_start: lea word(%rip), %rax\n ret\n.data\nword: .quad word", "as")
    for who, driver in drivers.items():
        out = where/f"{who}-bare"
        run(driver, "-pie", bare, "-o", str(out))
        check(out, [*flavor(who), "-pie", bare])
        check(out, [*flavor(who), "-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", bare], failure="different interpreter")
    weak = compile_("weak", """extern int maybe(void) __attribute__((weak)), datum __attribute__((weak));
        int (*f)(void) = maybe, *d = &datum;
        int main(void) { return (maybe ? maybe() : 0)+(f != 0)+(d != 0)+(&datum != 0); }""")
    for who, driver in drivers.items():
        for yes, no in (("dynamic", "nodynamic"), ("nodynamic", "dynamic")):
            out = where/f"{who}-{yes}"
            args = bench.argv("gcc", "-pie", weak, f"-Wl,-z,{yes}-undefined-weak", "-o", str(out))
            run(driver, *args)
            run(out)
            check(out, [*flavor(who), *args])
            if yes == "dynamic":
                check(out, [*flavor(who), *(a.replace("dynamic-undefined", "nodynamic-undefined") for a in args)],
                      failure="differs")
    calls = compile_("calls", """#include <stdio.h>
        #include <stdlib.h>
        int main(void) { void *p = malloc(3); puts("x"); free(p); return p == 0; }""")
    for who in ("lld", "bald"):
        for binding in ("now", "lazy"):
            out = where/f"{who}-{binding}"
            args = bench.argv("gcc", "-pie", calls, f"-Wl,-z,retpolineplt,-z,{binding}", "-o", str(out))
            run(drivers[who], *args)
            require(run(out) == "x\n", (who, binding, "wrong output"))
            check(out, ["--flavor=ld.lld", *args])
            # A file with ordinary entries is wrong for this command.
            plain = [str(where/"plain") if x == str(out) else x for x in bench.argv("gcc", "-pie", calls, f"-Wl,-z,{binding}", "-o", str(out))]
            run(drivers[who], *plain)
            check(where/"plain", ["--flavor=ld.lld", *args], failure="invalid PLT entry")
            good = out.read_bytes()
            (_, at), size = address(good, ".plt"), sections(good)[".plt"][1]
            copies = []
            for spot in range(at, at+size):
                if good[spot] != 0xcc:
                    bad = bytearray(good)
                    bad[spot] ^= 1
                    copies.append(bad)
            require(len(copies) > 50, (who, binding, "expected code"))
            refuse_copies(check.tool, out, good, copies, ["--flavor=ld.lld", *args])
    # A script in place of a library can include others, and check a number.
    run("gcc", "-shared", "-fPIC", "-xc", "-", "-o", str(where/"libreal.so"), source="int real(void) { return 5; }")
    asks = compile_("asks", "int real(void); int main(void) { return real()-5; }")
    (where/"more.ld").write_text("INPUT(-lreal)\n")
    for name, text in (("includes", "INCLUDE more.ld\n"), ("asserts", 'INPUT(-lreal)\nASSERT(1, "never")\n'), ("fails", 'ASSERT(0, "a false assertion")\n')):
        (where/f"lib{name}.so").write_text(text)
    for who, driver in {**drivers, "reference": bench.linkers["reference"]}.items():
        for name in ("includes", "asserts"):
            out = where/f"{who}-{name}"
            args = bench.argv("gcc", "-pie", asks, f"-L{where}", "-l"+name, f"-Wl,-rpath,{where}", "-o", str(out))
            run(driver, *args)
            run(out)
            check(out, [*flavor(who), *args])
            check(out, [a.replace("-l"+name, "-lfails") for a in args], failure="a false assertion")
    run("gcc", "-shared", "-fPIC", "-xc", "-", "-o", str(where/"liblarge.so"), source="char large[100] = {1}; char other[100];")
    sized = compile_("sized", ".globl main\nmain: mov size(%rip), %eax\n sub $100, %eax\n ret\n.data\nsize: .quad large@SIZE", "as")
    for who, driver in drivers.items():
        out = where/f"{who}-sized"
        args = bench.argv("gcc", "-no-pie", sized, str(where/"liblarge.so"), "-o", str(out))
        run(driver, *args)
        run(out)
        check(out, [*flavor(who), *args])
        good = out.read_bytes()
        table, size = sections(good)[".rela.dyn"]
        row, = [p for p in range(table, table+size, 24) if struct.unpack_from("<I", good, p+8)[0] == 33]
        copies = []
        for spot in (row, row+8, row+12, row+16):
            bad = bytearray(good)
            bad[spot] ^= 1
            copies.append(bad)
        refuse_copies(check.tool, out, good, copies, [*flavor(who), *args])


def size_fields(bench, check, where):
    """Two adjacent four-byte writes, an eight-byte write and a final four-byte field."""
    lib, obj = where/"libsize.so", where/"sizes.o"
    run("gcc", "-shared", "-fPIC", "-xc", "-", "-o", lib, source="char large[100]={1}, other[99]={1};")
    run("as", "-o", obj, source="""
        .globl main
        main:
            mov sizes(%rip), %eax
            sub $97, %eax
            jne done
            cmpl $100, sizes+4(%rip)
            jne fail
            cmpq $101, sizes+8(%rip)
            jne fail
            cmpl $42, sizes+16(%rip)
            jne fail
            cmpl $100, sizes+24(%rip)
            je done
        fail: mov $1, %eax
        done: ret
        .data
        .zero 16
        sizes:
            .long large@SIZE-3
            .long other@SIZE+1
            .quad large@SIZE+1
            .reloc ., R_X86_64_SIZE32, sizes+14
            .long 0
            .long 0xabcdef01
            .long large@SIZE
        .size sizes, .-sizes
        .section .note.GNU-stack, "", @progbits
    """)
    for who in ("gnu", "lld", "bald"):
        out = where/who
        args = bench.argv("gcc", "-no-pie", str(obj), str(lib), "-o", str(out))
        run(bench.linkers[who], *args)
        run(out)
        if who != "gnu":
            args = ["--flavor=ld.lld", *args]
        check(out, args)
        good = out.read_bytes()
        table, size = sections(good)[".rela.dyn"]
        rows = sorted((site, p, code, sym) for p in range(table, table+size, 24)
                      for site, code, sym in [struct.unpack_from("<QII", good, p)] if code in (32, 33))
        start, first, _, _ = rows[0]
        require([(site-start, code) for site, _, code, _ in rows] == [(0, 32), (4, 32), (8, 33), (24, 32)], rows)
        base, pos = address(good, ".data")
        data = pos+start-base
        # The loader replaces exactly these bytes. Leave the static SIZE32 and its neighbour alone.
        changed = bytearray(good)
        changed[data:data+16] = b'X'*16
        changed[data+24:data+28] = b'Y'*4
        out.write_bytes(changed)
        run(out)
        check(out, args)
        out.write_bytes(good)
        copies = []
        for offset, fmt, value in [(first+12, "I", 0), (first+12, "I", rows[1][3]), (first+16, "q", -2),
                                   (first+16, "q", 2**32-3), (first+8, "I", 33), (rows[2][1]+8, "I", 32),
                                   (rows[-1][1]+8, "I", 33), (rows[-1][1], "Q", start+25),
                                   (first, "Q", start+1), (data+16, "I", 41), (data+20, "I", 0)]:
            copies.append(bytearray(good))
            struct.pack_into("<"+fmt, copies[-1], offset, value)
        refuse_copies(check.tool, out, good, copies, args)
        if who == "gnu":
            rel_tables(check, out, good, args, start-16)


def rel_tables(check, out, good, args, address_):
    """Use GNU ld's spare dynamic tags and a zero Elf64_Rel just before the sizes."""
    table, size = sections(good)[".dynamic"]
    end = next(p for p in range(table, table+size, 16) if not any(good[p:p+8]))
    require(end+80 <= table+size, "need four spare dynamic tags")

    def with_tags(tags):
        b = bytearray(good)
        for i, pair in enumerate(tags):
            struct.pack_into("<QQ", b, end+16*i, *pair)
        return b

    tags = [(17, address_), (18, 16), (19, 16)]
    for n in (0, 16):
        out.write_bytes(with_tags([tags[0], (18, n), tags[2]]))
        run(out)
        check(out, args)
    for extra, status in [([(0x6ffffff9, 3)], 1), (tags[:2], 1), ([tags[0], (18, 15), tags[2]], 1), (tags[:2]+[(19, 24)], 1),
                          ([(17, 2**64-1), *tags[1:]], 1), (tags+[(17, address_)], 1),
                          (tags+[(0x6ffffffa, 1)], 2), ([(17, address_+24), *tags[1:]], 2)]:
        out.write_bytes(with_tags(extra))
        result = subprocess.run([check.tool, out, *args], capture_output=True)
        require(result.returncode == status, (extra, result))
    out.write_bytes(good)


def starts(bench, check, where):
    """Addresses that the command gives to sections, and a program without an entry symbol."""
    obj = where/"starts.o"
    run("as", "-o", str(obj), source=STARTS)
    named = ["-Ttext=0x500000", "-Tdata", "600000", "-Tbss=0x610000", "--section-start=.fixed=0x620000"]
    for who, linker in bench.linkers.items():
        out = where/who
        flavor = [] if who in ("reference", "gnu") else ["--flavor=ld.lld"]
        run(linker, *named, str(obj), "-o", str(out))
        places = [address(out.read_bytes(), n)[0] for n in (".text", ".data", ".bss", ".fixed")]
        require(places == [0x500000, 0x600000, 0x610000, 0x620000], (who, places))
        check(out, [*flavor, *named, str(obj)])
        # The last address counts.
        check(out, [*flavor, "-Ttext=0x700000", *named, str(obj)])
        for other, name in (("-Ttext=0x500010", ".text"), ("-Tdata=0x600008", ".data"), ("-Tbss=0x610008", ".bss"),
                            ("--section-start=.fixed=0x620008", ".fixed")):
            check(out, [*flavor, *named, other, str(obj)], failure=f"({name}) is not at the address")
        # The addresses come from the section headers, so those have to tell the truth.
        good = out.read_bytes()
        headers, = struct.unpack_from("<Q", good, 40)
        count, = struct.unpack_from("<H", good, 60)
        row = next(p for p in range(headers, headers+64*count, 64) if struct.unpack_from("<Q", good, p+16)[0] == 0x500000)
        moved, short, bare = bytearray(good), bytearray(good), bytearray(good)
        struct.pack_into("<Q", moved, row+16, 0x500010)
        struct.pack_into("<Q", short, row+32, 1)
        struct.pack_into("<Q", bare, 40, 0)
        refuse_copies(check.tool, out, good, [moved, short], [*flavor, *named, str(obj)],
                      ["is not at the address", "does not hold its contents"])
        (where/"bare").write_bytes(bare)
        run(check.tool, where/"bare", *flavor, *named, str(obj), failure="unsupported address")
        if who == "reference":
            continue  # It has no zstd compressor.
        # Debug information is not loaded, so how it is packed does not matter here.
        packed = where/(who+"-zstd")
        zstd = ["--compress-debug-sections=zstd", str(obj)]
        run(linker, *zstd, "-o", str(packed))
        name = sections(packed.read_bytes())[".debug_str"][0]
        require(struct.unpack_from("<I", packed.read_bytes(), name)[0] == 2, (who, "expected zstd"))
        check(packed, [*flavor, *zstd])
    unnamed = where/"unnamed.o"
    run("as", "-o", str(unnamed), source=STARTS.replace("_start", "other"))
    out = where/"unnamed"
    run(bench.linkers["gnu"], str(unnamed), "-o", str(out))
    check(out, [str(unnamed)])
    good = out.read_bytes()
    bad = bytearray(good)
    struct.pack_into("<Q", bad, 24, struct.unpack_from("<Q", good, 24)[0]+1)
    refuse_copies(check.tool, out, good, [bad], [str(unnamed)])


def leb(value):
    """Signed LEB128."""
    out = bytearray()
    while not -64 <= value < 64:
        out.append(value & 127 | 128)
        value >>= 7
    return bytes([*out, value & 127])


def compact(data):
    """Rewrite the RELA tables of an object as CREL, as `clang -Wa,--crel` does from version 19 on."""
    data = bytearray(data)
    headers, = struct.unpack_from("<Q", data, 40)
    for p in range(headers, headers+64*struct.unpack_from("<H", data, 60)[0], 64):
        if struct.unpack_from("<I", data, p+4)[0] != 4:
            continue
        start, size = struct.unpack_from("<QQ", data, p+24)
        rows = [struct.unpack_from("<QIIq", data, q) for q in range(start, start+size, 24)]
        # The number of rows, and that they have addends.
        header, out = len(rows)*8+4, bytearray()
        while header > 127:
            out.append(header & 127 | 128)
            header >>= 7
        out.append(header)
        old = [0, 0, 0, 0]
        for at, code, symbol, addend in rows:
            step = at-old[0] & (1 << 64)-1
            flags = (symbol != old[1]) | (code != old[2]) << 1 | (addend != old[3]) << 2
            first = (step & 15) << 3 | flags
            step >>= 4
            out.append(first | 128 if step else first)
            while step:
                out.append(step & 127 | (128 if step > 127 else 0))
                step >>= 7
            for new, last in ((symbol, old[1]), (code, old[2]), (addend, old[3])):
                if new != last:
                    out += leb(new-last)
            old = [at, symbol, code, addend]
        struct.pack_into("<I", data, p+4, 0x40000014)
        struct.pack_into("<QQ", data, p+24, len(data), len(out))
        struct.pack_into("<QQ", data, p+48, 1, 1)
        data += out
    return bytes(data)


def crel(bench, check, clang, where):
    """The compact relocations that Chrome's objects have."""
    (where/"a.cc").write_text(COMPACT)
    cxx = str(Path(clang).with_name(Path(clang).name.replace("clang", "clang++")))
    run(clang if clang.endswith("++") else cxx, "-O1", "-fPIE", "-c", str(where/"a.cc"), "-o", str(where/"plain.o"))
    (where/"packed.o").write_bytes(compact((where/"plain.o").read_bytes()))
    for who in ("lld", "bald", "reference"):
        out = where/who
        plain, packed = (bench.argv("g++", "-pie", str(where/f"{n}.o"), "-o", str(out)) for n in ("plain", "packed"))
        # Older versions of LLD do not read them. The program is the same either way.
        run(bench.linkers[who], *(plain if who == "lld" else packed))
        require(run(out) == "42 3\n", (who, "wrong output"))
        flavor = [] if who == "reference" else ["--flavor=ld.lld"]
        check(out, [*flavor, *packed])
        good = out.read_bytes()
        place, text = address(good, ".text")
        call = good.index(b"\xe8", symbols(str(out))["main"][0]-place+text)
        bad = bytearray(good)
        bad[call+1] ^= 1
        refuse_copies(check.tool, out, good, [bad], [*flavor, *packed])
    # A row that names a symbol which the object does not have, and a table that ends too early.
    data = (where/"packed.o").read_bytes()
    headers, = struct.unpack_from("<Q", data, 40)
    row = next(p for p in range(headers, len(data), 64) if struct.unpack_from("<I", data, p+4)[0] == 0x40000014)
    short = bytearray(data)
    struct.pack_into("<Q", short, row+32, struct.unpack_from("<Q", data, row+32)[0]-1)
    (where/"packed.o").write_bytes(short)
    run(check.tool, where/"bald", "--flavor=ld.lld", *packed, failure="CREL")


def rust(bench, check, where):
    """The standard library has older objects, tables of distances and many private functions."""
    (where/"main.rs").write_text('fn main() { println!("{:?}", std::env::args().count().checked_add(1)); }')
    command = ["rustc", "-O", "main.rs", "-Clinker-features=-lld", "-Csave-temps", "--print=link-args", "-o", "main"]
    p = subprocess.run(command, cwd=where, text=True, capture_output=True)
    require(p.returncode == 0, p.stderr)
    # Rust deletes its own temporary object, which only names exported symbols.
    driver = [a for a in shlex.split(p.stdout.splitlines()[-1]) if Path(where/a).exists() or not a.endswith("symbols.o")]
    while "=" in driver[0] or driver[0] == "env":
        driver.pop(0)
    driver = [str(where/a) if a.endswith(".rcgu.o") else a for a in driver]
    at = driver.index("-o")
    for who, linker in bench.linkers.items():
        out = where/who
        driver[at+1] = str(out)
        args = bench.argv(*driver)
        run(linker, *args)
        require(run(out) == "Some(2)\n", (who, "wrong output"))
        check(out, args)


def distances(data, p):
    """Whether the table of DISTANCES is at position `p`."""
    places = [p+struct.unpack_from("<i", data, p+i)[0] if p+8 <= len(data) else -1 for i in (0, 4)]
    return all(q >= 0 and data[q:q+4] == text for q, text in zip(places, (b"one\0", b"two\0")))


def threads(bench, check, clang, where):
    """One job for each model of thread-local access, in programs and libraries."""
    [outside, user] = compile_all("gcc", [OUTSIDE, USER], ["-fPIC"], where)
    library = where/"libouter.so"
    run("gcc", "-shared", outside, "-Wl,-soname,libouter.so", "-o", str(library))
    models = ["global-dynamic", "local-dynamic", "initial-exec"]
    flags = [("gcc", ["-ftls-model="+m, "-mtls-dialect="+d, *plt]) for m in models for d in ("gnu", "gnu2")
             for plt in ([], ["-fno-plt"])] + [(clang, ["-ftls-model="+m]) for m in models]

    def model(n, cc, options):
        folder = where/str(n)
        folder.mkdir()
        # Only the general model can reach a variable of another module by itself.
        visible = ["-DOWN=", "-DOTHER="] if "local-dynamic" not in options[0] else [
            '-DOWN=__attribute__((visibility("hidden")))', '-DOTHER=__attribute__((tls_model("initial-exec")))']
        [obj] = compile_all(cc, [THREAD], ["-O2", "-fPIC", *options, *visible], folder)
        for kind in ("-shared", "-pie", "-no-pie"):
            inputs = [obj, str(library)] + ([user] if kind != "-shared" else [])
            for who, linker in bench.linkers.items():
                out = folder/f"{who}{kind}"
                args = bench.argv("gcc", kind, *inputs, f"-Wl,-rpath,{where}", "-o", str(out))
                run(linker, *args)
                if kind != "-shared":
                    run(out)
                require("Followed " in check(out, args), (who, kind, options))
                if "-fno-plt" not in options:
                    broken(check, out, args)
    def lazy():
        """A library without storage of its own, which GNU ld gives lazy descriptors."""
        folder = where/"lazy"
        folder.mkdir()
        source = "extern __thread int errno_like; int *outside(void) { return &errno_like; }"
        [obj] = compile_all("gcc", [source], ["-O2", "-fPIC", "-mtls-dialect=gnu2"], folder)
        args = ["-shared", "-z", "lazy", "--eh-frame-hdr", obj, str(library)]
        for who, linker in bench.linkers.items():
            out = folder/who
            run(linker, *args, "-o", str(out))
            check(out, args)
        data = (folder/"gnu").read_bytes()
        table = sections(data)
        at, size = table[".dynamic"]
        tags = {struct.unpack_from("<Q", data, p)[0]: p for p in range(at, at+size, 16)}
        code, word = tags[0x6ffffef6], tags[0x6ffffef7]
        start, _ = table[".plt"]
        copies = []
        # Its address, either tag, and its two instructions after ENDBR64.
        for spot in (code, code+8, word, word+8, start+16, start+22, start+28):
            bad = bytearray(data)
            bad[spot] ^= 1
            copies.append(bad)
        refuse_copies(check.tool, folder/"gnu", data, copies, args)
    return [(lazy,)] + [(model, n, cc, options) for n, (cc, options) in enumerate(flags)]


def broken(check, out, args):
    """Change each kind of field that a thread-local access can depend on."""
    good = out.read_bytes()
    table = sections(good)
    text, size = table[".text"]
    spots = []
    # A field of the block, in code, and what the loader gets to store.
    for pattern, delta in [(b"\x64\x48\x8b\x04\x25", 5), (b"\x64\x48\x8b", 1)]:
        at = good.find(pattern, text, text+size)
        if at >= 0:
            spots.append(at+delta)
    at, length = table[".rela.dyn"]
    for p in range(at, at+length, 24):
        kind, = struct.unpack_from("<I", good, p+8)
        # The loader ignores the addend of a request for a module.
        if kind in (16, 17, 18, 36):
            spots += [p+8, p+12] + ([p+16] if kind != 16 else [])
    ph = [p for p in segments(good) if struct.unpack_from("<I", good, p)[0] == 7]
    require(len(ph) == 1, (out, "missing TLS segment"))
    spots += [ph[0]+16, table[".tdata"][0]+4]
    if out.name.endswith("-shared"):
        # What the loader reads to find a definition: its type and size, and
        # the end of the hash table.
        at, length = table[".dynsym"]
        row = next(p for p in range(at, at+length, 24) if struct.unpack_from("<H", good, p+6)[0])
        spots += [row+4, row+16, sum(table[".gnu.hash"])-1]
    copies = []
    for spot in spots:
        data = bytearray(good)
        data[spot] ^= 0x80 if spot == ph[0]+16 else 1
        copies.append(data)
    refuse_copies(check.tool, out, good, copies, args)


def followed(tool, path, args, failure=None):
    """Compare a file. The theorems of SystemLinkTlsCompareProofs must cover each thread-local access."""
    text = run(tool, path, *args, failure=failure)
    if failure is None and (found := re.search(r"Followed (\d+) of (\d+) thread", text)):
        require(found[1] == found[2], (path, found[0]))
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    tool = options.reference.resolve().with_name("LinkReferenceCompare")

    def check(path, args, failure=None):
        return followed(tool, path, args, failure)
    check.tool = tool

    def program(where, cc, sources, flags, ld):
        objects = compile_all(cc, sources, flags, where)
        for who, linker in bench.linkers.items():
            if who == "lld" and sources == [OLD]:
                continue
            args = bench.argv(cc, *objects, *ld, "-o", str(where/who))
            run(linker, *args)
            # Bald has the order of LLD by default. It decides which archive members come first.
            order = ["--flavor=ld.lld"] if who in ("lld", "bald") else []
            text = check(where/who, order+args)
            require("dynamic and" in text and ("Compared 0 " in text) == ("static" in where.name), (who, text))

    with tempfile.TemporaryDirectory(prefix="link-compare-") as root, ThreadPoolExecutor(4) as pool:
        def folder(name):
            (Path(root)/name).mkdir()
            return Path(root)/name
        jobs = [pool.submit(damages, bench, check, folder("damages")),
                pool.submit(libraries, bench, check, folder("libraries")),
                pool.submit(operands, bench, check, folder("operands")),
                pool.submit(tables, bench, check, folder("tables")),
                pool.submit(folds, bench, check, options.clang, folder("folds")),
                pool.submit(spare, bench, check, options.clang, folder("spare")),
                pool.submit(kept, bench, check, options.clang, folder("kept")),
                pool.submit(empty, bench, check, options.clang, folder("empty")),
                pool.submit(members, bench, check, folder("members")),
                pool.submit(mixed, bench, check, folder("mixed")),
                pool.submit(ends, bench, check, folder("ends")),
                pool.submit(wrapped, bench, check, folder("wrapped")),
                pool.submit(renamed, bench, folder("renamed")),
                pool.submit(followers, bench, check, folder("followers")),
                pool.submit(coincidence, bench, check, folder("coincidence")),
                pool.submit(loader, bench, check, folder("loader")),
                pool.submit(size_fields, bench, check, folder("sizes")),
                pool.submit(starts, bench, check, folder("starts")),
                pool.submit(crel, bench, check, options.clang, folder("crel")),
                pool.submit(rust, bench, check, folder("rust"))]
        special = len(jobs)
        models = [pool.submit(*job) for job in threads(bench, check, options.clang, folder("threads"))]
        jobs += [pool.submit(program, folder(name), cc, sources, flags, ld)
                 for name, cc, sources, flags, ld, _ in programs(options.clang)]
        for job in [*jobs, *models]:
            job.result()
    print(f"compared {len(jobs)-special} programs, {12*(len(models)-1)} files with thread-local accesses and 6 libraries from four linkers, and rejected damaged files")


if __name__ == "__main__":
    main()
