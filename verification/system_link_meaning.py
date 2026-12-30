"""Check what each linker makes of real commands against `Meaning.Means`.

GNU ld, LLD and Bald link every program from the exact arguments of a compiler driver. The files must
mean what the command says, and so must our own link. Then copies with one damaged part must not.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import system_link
import system_link_languages
from link_reference_tools import driver_arguments, require, run

MODES = {"dynamic": ["-no-pie"], "pie": ["-pie"], "static": ["-static"], "static-pie": ["-static-pie"], "shared": ["-shared"]}
REFUSED = "all refuse"
# GNU ld 2.42 gives an indirect function one address in the data of a PIE and another in its code, so the program sees a difference.
# It also takes the PLT entry of a variable that code calls for the variable, so a load reads instructions.
FAULTS = {("aimed-pie", "gnu"): "differs: sections", ("called-dynamic", "gnu"): "differs: sections",
          # It doesn't let code of a PIE call a number, not even through the GOT.
          ("numbered-pie", "gnu"): "is disallowed", ("numbered-static-pie", "gnu"): "is disallowed",
          # LLD puts the tables for stack traces one after another, and readers only see the first.
          ("traced-dynamic", "lld"): "differs: stack traces, dynamic section",
          **{(f"traced-{mode}", "lld"): "differs: stack traces" for mode in ("pie", "static", "shared", "script-static")},
          **{(f"traced-{name}", "lld"): "differs: stack traces" for name in ("torn", "empty")},
          # A reader finds the row of the empty function and not that of the one behind it.
          ("traced-empty", "gnu"): "differs: stack traces",
          # LLD names a loader in a program without a dynamic section, and glibc's loader crashes on it.
          ("free-dynamic", "lld"): "differs: dynamic section", ("constants-dynamic", "lld"): "differs: dynamic section"}
CONSTANTS = "static const int table[] = {1, 2, 3, 4};\nvoid _start(void) { __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(*(const int *volatile *)&(const int *){table+2})); __builtin_unreachable(); }\n"
COPIED = """
#include <unistd.h>
extern char **environ;
void _start(void) { char **volatile *place = &environ; *place = *place; _exit(!*place); }
"""
JOINED = ["""
extern const long known; __asm__(".section .mixed,\\"a\\"\\n.balign 8\\n.globl known\\nknown: .quad 0x1122334455667788\\n.previous");
void _start(void) { __asm__ volatile("syscall" :: "a"(60), "D"((int)*(const volatile long *)&known & 127)); __builtin_unreachable(); }
""", """
__asm__(".section .mixed,\\"aw\\"\\n.balign 8\\nother: .quad 5\\n.section .jcr,\\"aw\\"\\n.balign 8\\n.quad other\\n.previous");
"""]
LARGE = """
extern char _edata[], __bss_start[], _end[]; int small = 5, zero;
__attribute__((section(".ldata,\\"awl\\",@progbits#"))) int large = 7;
__attribute__((section(".lbss,\\"awl\\",@nobits#"))) char distant[70000];
char *volatile ends[3] = {_edata, __bss_start, _end};
int main(void) { return large+small+zero+distant[3]+(ends[0] > ends[2]) != 12; }
"""
OFFERED = "static int one(void) { return 1; }\nstatic void *pick(void) { return one; }\nint offered(void) __attribute__((ifunc(\"pick\")));\nint main(void) { return 0; }\n"
MISSING = "extern void missing(void) __attribute__((weak)); void (*volatile table[2])(void) = {missing, 0}; int main(void) { return table[0] != 0; }\n"
# A linker can turn the first load into `lea` and the second into `mov $n`, but not the other way around.
RELAXED = """
.globl _start, x, n
_start: movq x@GOTPCREL(%rip), %rbx
movq n@GOTPCREL(%rip), %rcx
cmpq $0x1234, %rcx
setne %dil
subb $7, (%rbx)
orb (%rbx), %dil
movzbl %dil, %edi
movl $60, %eax
syscall
.data
x: .long 7
n = 0x1234
.section .note.GNU-stack,"",@progbits
"""
NUMBERED = """
.globl _start, n
_start: xorl %edi, %edi
movl $60, %eax
syscall
call *n@GOTPCREL(%rip)
n = 0x1234
.section .note.GNU-stack,"",@progbits
"""
FREE = "static int work(int n) { return n+4; }\nvoid _start(void) { __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(work(3))); __builtin_unreachable(); }\n"


# Each reference here could lead to another place with the same contents. `aimed` changes them so.
AIMED = """
#include <stdio.h>
#include <string.h>
__thread int own = 3; __attribute__((noinline)) int mine(void) { return own; }
int target = 5; int *cell = &target;
extern const char other[]; __asm__(".pushsection .rodata\\n.globl other\\nother: .string \\"the same text\\"\\n.popsection");
__attribute__((noinline)) const char *first(void) { return "the same text"; }
__attribute__((noinline)) const char *second(void) { return "the same text"; }
static int one(void) { return 1; } static int (*pick(void))(void) { return one; }
int chosen(void) __attribute__((ifunc("pick")));
int (*known)(void) = chosen;
__attribute__((noinline)) int (*look(void))(void) { return chosen; }
__attribute__((noinline, naked)) int missing(void) { __asm__("cmpq $0, target@GOTPCREL(%rip)\\nsete %al\\nmovzbl %al, %eax\\nret"); }
__attribute__((noinline, naked)) int remote(void) { __asm__("leaq _GLOBAL_OFFSET_TABLE_(%rip), %rcx\\nmovabsq $target@GOT, %rax\\ncmpq $0, (%rcx,%rax)\\nsete %al\\nmovzbl %al, %eax\\nret"); }
extern const char zeros[]; __asm__(".pushsection .rozero,\\"a\\",@nobits\\n.globl zeros\\nzeros: .zero 64\\n.popsection");
int (*held)(const char *) = puts;
int main(void) { if (held("held") < 0) return 4; held = 0; if (puts("again") < 0) return 5; cell = 0; if (zeros[5] || mine() != 3) return 2; if (known != look() || known() != 1) return 3; known = 0; return first() == second() && chosen() == 1 && !missing() && !remote() && strlen(other) == 13 ? 0 : 1; }
"""

# A variable of the C library that code calls and reads. Then its copy is the only place for the call.
CALLED = "extern char **environ;\nint main(int n, char **v) { if (n > 5) ((void (*)(void)) &environ)(); return environ == 0; }\n"

# Two names for one indirect function, and startup code like that of the C library, which calls the resolvers and can look for the program
# headers behind the ELF header.
TWINS = """
struct record { unsigned long site, info, resolver; };
extern const struct record __rela_iplt_start[] __attribute__((visibility("hidden"))), __rela_iplt_end[] __attribute__((visibility("hidden")));
static int seven(void) { return 7; }
static int (*pick(void))(void) { return seven; }
extern const char __ehdr_start[] __attribute__((visibility("hidden")));
/* So no page of the file is in memory twice. */
static volatile char variables[3*4096] = {1};
int first(void) __attribute__((ifunc("pick"))), second(void) __attribute__((ifunc("pick")));
void _start(void) {
  for (const struct record *r = __rela_iplt_start; r < __rela_iplt_end; r++) {
    if (r->info != 37) __builtin_trap();
    *(unsigned long *)r->site = ((unsigned long (*)(void))r->resolver)();
  }
  const unsigned *headers = (const unsigned *)(__ehdr_start + *(const unsigned long *)(__ehdr_start+32));
  if (*headers != 6 && *headers != 1 || *variables != 1) __builtin_trap();
  int sum = first(); sum += second();
  __asm__ volatile("syscall" :: "a"(60), "D"(sum)); __builtin_unreachable();
}
"""

# Each function has an unwind header of its own, as `ld.lld -r` leaves them. A linker keeps one, so the last records come to lower addresses than
# their offsets in this file.
# Linkers put notes of one alignment into one segment, also the one with the processor features.
NOTED = """
.globl _start,entry\n_start:\nentry: ret
.section .note.mine,"a",@note\n.balign 8\n.long 4, 8, 1\n.asciz "abc"\n.quad 5
.section .note.gnu.property,"a",@note\n.balign 8\n.long 4, 16, 5\n.asciz "GNU"\n.long 0xc0000002, 4, 3, 0
.section .note.GNU-stack,"",@progbits
"""

HEADERS = ".text\n.globl entry\nentry: ret\n" + "".join(f"""
.text\n.L{n}: ret\n.section .eh_frame,"a",@unwind
0: .long 20, 0\n.byte 1\n.string "zR"\n.uleb128 1\n.sleb128 -8\n.byte 16\n.uleb128 1\n.byte 27, 12, 7, 8, 144, 1, 0, 0
.long 20, .-0b, .L{n}-., 1, 0, 0""" for n in range(1000)) + '\n.section .note.GNU-stack,"",@progbits\n'


TRACED = """
int near(int);
int far(int x) { volatile int room[40]; room[x&7] = x; return room[x&7]*2; }
void _start(void) { __asm__ volatile("syscall" :: "a"(60), "D"(near(3)-7)); __builtin_unreachable(); }
"""

# An object whose table contradicts itself: `inner` starts in the row of `_start`, and the last row goes on behind the section.
TORN = """
.globl _start
_start: xorl %edi, %edi
movl $60, %eax
inner: syscall
last: ret
.section .sframe,"a",@progbits
.balign 8
.short 0xdee2
.byte 2, 0, 3, 0, -8, 0
.long 3, 3, 9, 0, 60
""" + "".join(f".long {name}-., {size}, {3*n}, 1, 0\n" for n, (name, size) in enumerate((("_start", 9), ("inner", 2), ("last", 5)))) + \
    ".byte 0, 3, 8\n"*3 + '.section .note.GNU-stack,"",@progbits\n'
# The empty function has the address of `_start`, which the script puts behind it.
EMPTY = """
.cfi_sections .sframe
.globl _start
_start: .cfi_startproc
xorl %edi, %edi
movl $60, %eax
syscall
.cfi_endproc
.section .text.unlikely,"ax",@progbits
cold: .cfi_startproc
ud2
.cfi_endproc
empty: .cfi_startproc
.cfi_endproc
.section .note.GNU-stack,"",@progbits
"""


def fitted(compiler, flags):
    """Flags for this compiler. Only GNU's assembler writes tables for stack traces."""
    return [*flags, *(["-fno-integrated-as"] if compiler.startswith("clang") and "-Wa,--gsframe" in flags else [])]


def cases():
    """A name, sources, flags for the compiler and flags for the link."""
    for mode, link in MODES.items():
        pic = ["-fPIC"] if mode == "shared" else []
        yield f"sort-{mode}", {"main.c": system_link.SORT, "work.c": system_link.WORK}, pic, [*link, "-lm", "-pthread"]
        yield f"start-{mode}", {"start.c": system_link.START}, ["-O1", *pic], link
        yield f"cxx-{mode}", {"stream.cc": system_link_languages.SOURCES["stream.cc"]}, ["-O1", *pic], [*link, "-pthread"]
        yield f"gc-{mode}", {"main.c": system_link.SORT, "work.c": system_link.WORK}, ["-O2", "-ffunction-sections", "-fdata-sections", *pic], \
            [*link, "-Wl,--gc-sections", "-lm", "-pthread"]
        yield f"free-{mode}", {"free.c": FREE}, pic, [*link, "-nostdlib"]
        yield f"constants-{mode}", {"constants.c": CONSTANTS}, ["-O1", "-fno-asynchronous-unwind-tables", "-fcf-protection=none", *pic], [*link, "-nostdlib"]
        if mode == "dynamic":
            yield "called-dynamic", {"called.c": CALLED}, ["-O1", "-fno-pie"], link
        if mode in ("dynamic", "pie"):
            # The C library's startup file has a constant that no code uses, and the option exports it.
            yield f"exported-{mode}", {"main.c": "int main(void) { return 0; }\n"}, pic, [*link, "-Wl,-E"]
        if mode != "shared":
            # The code for thread-local variables makes GNU ld leave an empty relocation in a static PIE.
            position = ["-fPIC"] if mode == "static-pie" else []
            yield f"aimed-{mode}", {"aimed.c": AIMED}, ["-O1", "-fcf-protection=none", *position], [*link, "-Wl,--eh-frame-hdr"]
    # In the large model, code counts from the GOT, and Clang's unwind records have distances of 8 bytes.
    for mode in ("dynamic", "pie"):
        yield f"large-{mode}", {"main.c": system_link.SORT, "work.c": system_link.WORK}, ["-mcmodel=large"], [*MODES[mode], "-lm", "-pthread"]
    # The program has no variable besides its copy of one of the C library.
    yield "copied-dynamic", {"copied.c": COPIED}, ["-O1", "-fno-pie", "-fcf-protection=none"], ["-no-pie", "-nostartfiles", "-Wl,-z,now"]
    yield "fixed-shared", {"fixed.c": "__thread int near = 5; int read_near(void) { return near; }\n"}, ["-O1", "-fPIC", "-ftls-model=initial-exec"], ["-shared"]
    # Two inputs have the same section, and only one of them writes there. Linkers make one section that is writable.
    for mode in ("static", "pie"):
        yield f"joined-{mode}", {"reads.c": JOINED[0], "writes.c": JOINED[1]}, ["-O1"], [*MODES[mode], "-nostdlib", "-Wl,--gc-sections"]
    # Nothing defines the name. GNU ld and Bald store a null pointer, and LLD asks the loader.
    yield "missing-pie", {"missing.c": MISSING}, ["-O1", "-fPIE"], ["-pie"]
    # Linkers put large data behind the end of the other data, which has the names.
    yield "large-data-pie", {"ends.c": LARGE}, ["-O1", "-fPIE", "-mcmodel=medium"], ["-pie"]
    # Only other modules can use this indirect function.
    yield "offered-pie", {"offered.c": OFFERED}, ["-O1", "-fPIE"], ["-pie", "-Wl,-E"]
    yield "twins-static", {"twins.c": TWINS}, ["-O1", "-fno-pie", "-fcf-protection=none", "-fno-asynchronous-unwind-tables"], ["-static", "-nostdlib"]
    for mode in ("pie", "static-pie"):
        yield f"relaxed-{mode}", {"relaxed.s": RELAXED}, [], [*MODES[mode], "-nostdlib"]
        yield f"numbered-{mode}", {"numbered.s": NUMBERED}, [], [*MODES[mode], "-nostdlib"]
    for mode in ("pie", "shared"):
        yield f"neighbours-{mode}", {"noted.s": NOTED}, [], [*MODES[mode], "-nostdlib"]
    yield "headers", {"headers.s": HEADERS}, [], ["-shared", "-nostdlib", "-Wl,--eh-frame-hdr"]
    # The assembler writes a table for stack traces, which linkers join and sort. With IBT, the row of GNU ld 2.42 for `.plt.sec`
    # covers the start of the code behind it, too. Version 2.44 is right.
    for mode in ("dynamic", "pie", "static", "shared"):
        yield f"traced-{mode}", {"last.c": "int far(int); int near(int x) { return far(x)+1; }\n", "start.c": TRACED}, \
            ["-O1", "-fno-stack-protector", "-fcf-protection=none", "-Wa,--gsframe", *(["-fPIC"] if mode == "shared" else [])], [*MODES[mode], "-nostdlib"]
    yield "traced-torn", {"torn.s": TORN}, [], ["-static", "-nostdlib"]
    yield "provider", {"provider.c": system_link.PROVIDER}, ["-fPIC"], ["-shared", "-Wl,-soname,libprovider.so"]


def scripted():
    """Cases whose last file is a linker script. It joins the tables for stack traces, too."""
    script = """ENTRY(_start) SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .notes : { *(.note.*) } . = ALIGN(0x1000);
        .text : { *(.text*) } . = ALIGN(0x1000); .eh_frame : { *(.eh_frame) } .sframe : { *(.sframe) } }"""
    for name, sources, flags, extra in cases():
        if name == "traced-static":
            yield "traced-script-static", {**sources, "joined.ld": script}, flags, [*extra, "-Wl,-T,joined.ld"]
            yield "traced-empty", {"empty.s": EMPTY, "joined.ld": script.replace("*(.text*)", "*(.text.unlikely) *(.text)")}, ["-Wa,--gsframe"], [*extra, "-Wl,-T,joined.ld"]


def damages(data, program):
    """Copies of a file with one part changed, by the name of the part."""
    u = struct.unpack_from
    out = {}

    def change(name, form, at, *new):
        bad = bytearray(data)
        struct.pack_into(form, bad, at, *new)
        out[name] = bytes(bad)

    entry, phoff = u("<QQ", data, 24)
    heads = [(phoff+56*i, *u("<IIQQQQQQ", data, phoff+56*i)) for i in range(u("<H", data, 56)[0])]
    loads = [h for h in heads if h[1] == 1]

    def near(a):
        return next(a-h[4]+h[3] for h in loads if h[4] <= a < h[4]+h[6])

    def sections():
        """The name, address and size of each section."""
        table = [u("<IIQQQQIIQQ", data, u("<Q", data, 40)[0]+64*i) for i in range(u("<H", data, 60)[0])]
        names = table[u("<H", data, 62)[0]][4]
        return [(data[names+s[0]:names+s[0]+20], s[3], s[5]) for s in table]

    change("type of the file", "<H", 16, 5-u("<H", data, 16)[0])
    if entry:
        change("entry point", "<Q", 24, entry+1)
        change("instruction", "B", near(entry), data[near(entry)] ^ 1)
    code = next(h for h in loads if h[2] & 1)
    for h in loads:
        if h[2] == 4 and b".rodata\0" in data:
            change("writable constants", "<I", h[0]+4, 6)
    change("writable code", "<I", code[0]+4, code[2] | 2)
    for h in heads:
        if h[1] == 0x6474e552:
            change("RELRO", "<I", h[0], 0)
        if h[1] == 0x6474e550:
            # The place of the record for the function at the entry point.
            for at in range(h[3]+12, h[3]+h[6], 8):
                if h[4]+u("<i", data, at)[0] == entry:
                    change("unwind table", "<I", at+4, u("<I", data, at+4)[0]+4)
                    record = near(h[4]+u("<i", data, at+4)[0])
                    change("shared unwind record", "<I", record+4-u("<I", data, record+4)[0]+4, 4)
            # A row for the PLT, whose record comes from the linker.
            plt = [s for s in sections() if s[0].startswith((b".plt", b".iplt"))]
            for at in range(h[3]+12, h[3]+12+8*u("<I", data, h[3]+8)[0], 8):
                if any(a <= h[4]+u("<i", data, at)[0] < a+n for _, a, n in plt):
                    change("unwind table for the PLT", "<I", at+4, u("<I", data, at+4)[0]+4)
        if h[1] == 0x6474e554 and u("<H", data, h[3])[0] == 0xdee2:
            change("header for stack traces", "<I", h[0], 0)
            change("order of stack traces", "B", h[3]+3, data[h[3]+3] ^ 1)
            count, _, _, index, steps = u("<5I", data, h[3]+8)
            # The PLT has rows, too, which come from the linker.
            made = [t for t in sections() if t[0].startswith((b".plt", b".iplt"))]
            at = [h[3]+28+index+20*i for i in range(count)]
            row = [r for r in at if not any(a <= h[4]+u("<i", data, r)[0] < a+n for _, a, n in made)][-1]
            change("start for stack traces", "<i", row, u("<i", data, row)[0]+1)
            change("size for stack traces", "<I", row+4, u("<I", data, row+4)[0] ^ 1)
            change("place of the steps", "<I", row+8, u("<I", data, row+8)[0]+1)
            step = h[3]+28+steps+u("<I", data, row+8)[0]
            change("a step of a stack trace", "B", step+2, data[step+2]+8)
            change("number of stack traces", "<I", h[3]+8, 0)
            a, b = at[-2:] if count > 1 else (0, 0)
            # The file of GNU ld for an empty function has them in the wrong order already.
            if u("<iI", data, a) < u("<iI", data, b):
                change("two stack traces in the wrong order", "40s", a, data[b:b+20]+data[a:a+20])
        if h[1] == 3:
            change("interpreter", "B", h[3]+1, data[h[3]+1] ^ 1)
        if h[1] == 7 and h[7] > 8:
            change("thread-local size", "<Q", h[0]+40, h[7]-8)
    # Which segments are there and where, as the kernel and the C library use them.
    spare = next((h for h in heads if h[1] in (4, 0x6474e553)), None)
    thread = next((h for h in heads if h[1] == 7), None)
    if spare and thread:
        change("second thread-local template", "<IIQQQQQQ", spare[0], *thread[1:7], thread[7]+128, thread[8])
    for h in heads:
        if h[1] == 0x6474e551:
            change("stack header", "<I", h[0], 0)
    if program:
        size = 56*len(heads)
        bad = bytearray(data)+data[phoff:phoff+size]
        struct.pack_into("<Q", bad, 32, len(data))
        out["program headers outside of memory"] = bytes(bad)
    for a, b in zip(loads, loads[1:]):
        if b[4] % 4096 and a[4]+a[7] <= b[4]//4096*4096:
            change("two segments in a page", "<Q", a[0]+40, b[4]-a[4])
            break
    change("alignment of a segment", "<Q", loads[0][0]+48, 8)
    tags = {}
    for h in heads:
        if h[1] == 2:
            for at in range(h[3], h[3]+h[6], 16):
                tags.setdefault(u("<Q", data, at)[0], (at, u("<Q", data, at+8)[0]))
    if 1 in tags:
        change("needed library", "<Q", tags[1][0], 21)
        # The loader calls no function of a filter, and glibc stops at it in a program.
        change("a tag that nobody asked for", "<Q", tags[1][0], 0x7fffffff)
    if thread:
        change("thread-local storage that no memory holds", "<Q", thread[0]+40, 2**62)
        change("more thread-local storage than anything needs", "<Q", thread[0]+40, thread[7]+2**40)
    for h in heads:
        if h[1] == 2:
            change("size of the dynamic section in memory", "<Q", h[0]+40, h[7]-16)
        # glibc takes the load address of a program from it.
        if h[1] == 6 and u("<H", data, 16)[0] == 3 and any(k[1] == 3 for k in heads):
            change("no header for the program headers", "<I", h[0], 0)
    if 21 in tags:
        # musl would apply such a table.
        change("relocations of the other kind", "<Q", tags[21][0], 17)
    # A loader stops at the last record of versions, and not after the number of them.
    for table, count, link, name in ((0x6ffffffe, 0x6fffffff, 12, "needed"), (0x6ffffffc, 0x6ffffffd, 16, "defined")):
        if table in tags:
            at = near(tags[table][1])
            for _ in range(tags[count][1]-1):
                at += u("<I", data, at+link)[0]
            change(f"no end of the {name} versions", "<I", at+link, 16)
    if 6 in tags and 1 in tags:
        change("a global symbol without a name", "B", near(tags[6][1])+4, 0x10)
    if 0x6ffffff9 in tags:
        change("count of relative relocations", "<Q", tags[0x6ffffff9][0]+8, tags[8][1]//24+1)
    if 7 in tags:
        first, size = near(tags[7][1]), tags[8][1]
        rows = [(at, *u("<QIIq", data, at)) for at in range(first, first+size, 24)]
        for kind, name in {8: "relative relocation", 6: "GOT relocation", 1: "word relocation", 5: "copy relocation"}.items():
            row = next((r for r in rows if r[2] == kind), None)
            if row and kind not in (5, 6):
                change(name, "<q", row[0]+16, row[4]+1)
            if row:
                change(name+" place", "<Q", row[0], row[1]+8)
        # glibc doesn't look for a hidden or local name, and other files find a row with a value.
        for row in rows:
            at = near(tags[6][1])+24*row[3]
            if row[2] == 6 and row[3] and u("<H", data, at+6)[0] == 0 and u("<Q", data, at+8)[0] == 0:
                change("a hidden name that the file asks for", "B", at+5, 2)
                change("a local name that the file asks for", "B", at+4, data[at+4] & 15)
                change("a missing name with a value", "<Q", at+8, 0x1000)
                break
        # glibc passes over such rows, so that the library uses its own variable.
        row = next((r for r in rows if r[2] == 5), None)
        if row:
            at = near(tags[6][1])+24*row[3]
            for name, i, new in (("local", 4, data[at+4] & 15), ("unknown binding of a", 4, data[at+4] & 15 | 0x50), ("hidden", 5, 2), ("unknown kind of a", 4, data[at+4] & 0xf0 | 9)):
                change(f"{name} copied variable", "B", at+i, new)
            if 0x6ffffff0 in tags:
                at = near(tags[0x6ffffff0][1])+2*row[3]
                change("hidden version of a copied variable", "<H", at, u("<H", data, at)[0] | 0x8000)
        # A kind that glibc refuses, a name outside of the table, and none where one is needed.
        row = next((r for r in rows if r[2] == 6), None)
        if row and row[3]:
            change("unknown kind of relocation", "<I", row[0]+8, 4)
            change("name of a relocation outside of the table", "<I", row[0]+12, 100000)
            change("relocation without a name", "<I", row[0]+12, 0)
        if not program and any(r[2] == 18 for r in rows) and 30 in tags:
            change("flag for fixed thread offsets", "<Q", tags[30][0]+8, tags[30][1] & ~0x10)
        relro = next((h for h in heads if h[1] == 0x6474e552), None)
        # A copy that the library cannot write may lie in the segment.
        copy = next((r[1] for r in rows if r[2] == 5 and relro and r[1] >= relro[4]+relro[7]), None)
        if copy:
            change("RELRO over a copy", "<Q", relro[0]+40, copy//4096*4096+4096-relro[4])
    for at, size in ((7, 8), (23, 2)):
        if at in tags and size in tags:
            for row in range(near(tags[at][1]), near(tags[at][1])+tags[size][1], 24):
                if u("<I", data, row+8)[0] == 0:
                    change("a relocation of read-only memory", "<QQQ", row, loads[0][4]+8, 8, 0)
    # Without libraries, GNU ld can leave slots that nothing uses.
    if 23 in tags and 1 in tags:
        at = near(tags[23][1])
        change("jump slot", "<I", at+12, u("<I", data, at+12)[0]+1)
        if u("<I", data, at+8)[0] == 7:
            change("addend of a jump slot", "<q", at+16, 1)
    if 20 in tags:
        change("form of the relocations for the PLT", "<Q", tags[20][0]+8, 17)
    if 25 in tags and tags[27][1]:
        change("constructor count", "<Q", tags[27][0]+8, tags[27][1]-8)
    if 6 in tags and 0x6ffffef5 in tags:
        table, at = near(tags[6][1]), near(tags[0x6ffffef5][1])
        buckets, first, bloom, _ = u("<IIII", data, at)
        chain = at+16+8*bloom+4*buckets
        # The table can start with names that are not defined.
        last = max(u(f"<{buckets}I", data, at+16+8*bloom))
        if not last:
            # Nobody finds a name in this table, but the loader looks for those of other files here.
            bad = bytearray(data)
            struct.pack_into("<Q", bad, at+16, 2**64-1)
            struct.pack_into("<I", bad, at+16+8*bloom, 0x10000000)
            out["hash table without names"] = bytes(bad)
        own = next((i for i in range(first, last+1) if u("<H", data, table+24*i+6)[0] and u("<Q", data, table+24*i+16)[0]), None)
        if own:
            change("hash table", "<I", chain+4*(own-first), u("<I", data, chain+4*(own-first))[0] ^ 2)
            row = table+24*own
            change("exported value", "<Q", row+8, u("<Q", data, row+8)[0]+1)
            change("exported name", "<I", row, u("<I", data, row)[0]+1)
        if 0x6ffffff0 in tags:
            versions = near(tags[0x6ffffff0][1])
            for i in range(1, first):
                if u("<H", data, versions+2*i)[0] > 1:
                    change("version", "<H", versions+2*i, 1)
                    # A name that the file asks for, with a number that has no record. glibc runs that here.
                    change("number of a version", "<H", versions+2*i, 0x7ffe)
                    break
    return out


def aimed(data):
    """Copies in which one reference leads to another place with the same contents."""
    u = struct.unpack_from
    out = {}
    heads = [u("<IIQQQQQQ", data, u("<Q", data, 32)[0]+56*i) for i in range(u("<H", data, 56)[0])]
    near = lambda a: next(a-h[3]+h[2] for h in heads if h[0] == 1 and h[3] <= a < h[3]+h[5])
    table = [u("<IIQQQQIIQQ", data, u("<Q", data, 40)[0]+64*i) for i in range(u("<H", data, 60)[0])]
    rows = next(s for s in table if s[1] == 2)
    names = table[rows[6]][4]
    at = {}
    for i in range(rows[5]//24):
        name, _, _, _, value, size = u("<IBBHQQ", data, rows[4]+24*i)
        at[data[names+name:data.index(b"\0", names+name)].decode()] = (value, size)

    # The startup code of a static program goes through a list of records, and registers the unwind records up to a zero.
    end = at.get("__rela_iplt_end", (0, 0))[0]
    code = next(h for h in heads if h[0] == 1 and h[1] & 1)
    if end and data[near(end-1)+1:near(end-1)+25] == bytes(24):
        word = struct.pack("<I", end)
        place = data.find(word, code[2], code[2]+code[5])
        if place >= 0 and data.find(word, place+1, code[2]+code[5]) < 0:
            out["an empty record for the startup code"] = data[:place]+struct.pack("<I", end+24)+data[place+4:]
    if not any(h[0] == 3 for h in heads) and u("<H", data, 16)[0] == 2:
        text = next((s for s in table if data[table[u("<H", data, 62)[0]][4]+s[0]:].startswith(b".eh_frame\0")), None)
        stop = text and text[4]
        while text and stop+4 <= text[4]+text[5] and any(data[stop:stop+4]):
            stop += 4+u("<I", data, stop)[0]
        if text and stop+4 <= text[4]+text[5]:
            out["no end of the unwind records"] = data[:stop]+b"\xf0\xff\xff\x0f"+data[stop+4:]
            # The symbol table starts with zeros, but it isn't in memory.
            far = next(s[4] for s in table if s[1] == 2)
            out["an end of the unwind records outside of memory"] = data[:stop]+struct.pack("<I", far-stop-4)+data[stop+4:]

    # A resolver can also fill a pointer of the program. No other code should jump through it.
    pointer = at["known"][0]
    fills = [(row, *u("<QQQ", data, row)) for s in table if s[1] == 4 for row in range(s[4], s[4]+s[5], 24)]
    function = next((f for _, site, info, f in fills if site == pointer and info == 37), None)
    slot = next((site for _, site, info, f in fills if f == function and info == 37 and site != pointer), None)
    if function and slot:
        for p in range(code[2], code[2]+code[5]-6):
            if data[p:p+2] == b"\xff\x25" and p-code[2]+code[3]+6+u("<i", data, p+2)[0] == slot:
                out["a jump through a variable"] = data[:p+2]+struct.pack("<i", pointer-(p-code[2]+code[3]+6))+data[p+6:]

    # The loader fills a pointer to a function of a library, too.
    pointer = at["held"][0]
    fills = [(site, info >> 32, info % 2**32) for s in table if s[1] == 4 for site, info, _ in struct.iter_unpack("<QQQ", data[s[4]:s[4]+s[5]])]
    symbol = next((n for site, n, kind in fills if site == pointer and kind == 1), None)
    slot = next((site for site, n, kind in fills if n == symbol and kind in (6, 7)), None)
    if symbol and slot:
        for p in range(code[2], code[2]+code[5]-6):
            if data[p:p+2] == b"\xff\x25" and p-code[2]+code[3]+6+u("<i", data, p+2)[0] == slot:
                out["a call of a library through a variable"] = data[:p+2]+struct.pack("<i", pointer-(p-code[2]+code[3]+6))+data[p+6:]

    def turn(what, function, opcode, length, to):
        """The instruction with this start in a function gets another address."""
        value, size = at[function]
        place = data.find(opcode, near(value), near(value)+size)
        if place < 0:
            return
        there = value+place-near(value)
        bad = bytearray(data)
        struct.pack_into("<i", bad, place+len(opcode), to-(there+length))
        out[what] = bytes(bad)

    turn("another copy of a string", "second", b"\x48\x8d\x05", 7, at["other"][0])
    turn("a variable as a word of the GOT", "missing", b"\x48\x83\x3d", 8, at["cell"][0])
    # Code of the large model counts from the start of the table.
    value, size = at["remote"]
    place = near(value)
    assert data[place:place+3] == b"\x48\x8d\x0d" and data[place+7:place+9] == b"\x48\xb8"
    table = value+7+u("<i", data, place+3)[0]
    out["a variable as a far word of the GOT"] = data[:place+9]+struct.pack("<q", at["cell"][0]-table)+data[place+17:]
    return out


def called(data):
    """A copy in which the call of a variable goes to the word behind it. A linker can also give the call an entry of the PLT."""
    u = struct.unpack_from
    heads = [u("<IIQQQQQQ", data, u("<Q", data, 32)[0]+56*i) for i in range(u("<H", data, 56)[0])]
    code = next(h for h in heads if h[0] == 1 and h[1] & 1)
    table = [u("<IIQQQQIIQQ", data, u("<Q", data, 40)[0]+64*i) for i in range(u("<H", data, 60)[0])]
    copies = [site for s in table if s[1] == 4 for site, info, _ in struct.iter_unpack("<QQQ", data[s[4]:s[4]+s[5]]) if info % 2**32 == 5]
    out = {}
    for p in range(code[2], code[2]+code[5]-4):
        to = p-code[2]+code[3]+5+u("<i", data, p+1)[0]
        if data[p] == 0xe8 and to in copies:
            out["a call behind a variable"] = data[:p+1]+struct.pack("<i", u("<i", data, p+1)[0]+8)+data[p+5:]
    return out


def twins(data):
    """Copies in which the second call uses the entry of the first, so that nothing uses one record of the startup code, and
    copies in which an entry starts in the last bytes of a page of code and ends in data."""
    u = struct.unpack_from
    out = {}
    heads = [u("<IIQQQQQQ", data, u("<Q", data, 32)[0]+56*i) for i in range(u("<H", data, 56)[0])]
    loads = [h for h in heads if h[0] == 1]
    near = lambda a: next(a-h[3]+h[2] for h in loads if h[3] <= a < h[3]+h[5])
    number = next(i for i, h in enumerate(heads) if h[0] == 1 and h[1] & 1)
    code = heads[number]
    calls = []
    for p in range(code[2], code[2]+code[5]-4):
        to = p-code[2]+code[3]+5+u("<i", data, p+1)[0]
        if data[p] == 0xe8 and code[3] <= to < code[3]+code[5] and data[near(to):near(to)+2] == b"\xff\x25":
            calls.append((p, to, to+6+u("<i", data, near(to)+2)[0]))
    (_, entry, used), (second, _, spare) = calls
    place = lambda p, to: struct.pack("<i", to-(p-code[2]+code[3]+5))
    turned = data[:second+1]+place(second, entry)+data[second+5:]
    record = data.index(struct.pack("<QQ", spare, 37))
    out["one entry for two names"] = turned
    for name, kind in ("a relative relocation", 8), ("an empty relocation", 0):
        out[name+" for the startup code"] = turned[:record+8]+struct.pack("<Q", kind)+turned[record+16:]
    # The headers at the end of the last segment, which LLD puts at another distance in memory than in the file.
    last, start = heads.index(loads[-1]), u("<Q", data, 32)[0]
    end, size = loads[-1][2]+loads[-1][5], 56*len(heads)
    if loads[-1][5] == loads[-1][6] and loads[-1][3]-loads[-1][2] != loads[0][3]:
        bad = bytearray(data)
        struct.pack_into("<QQ", bad, start+56*last+32, loads[-1][5]+size, loads[-1][6]+size)
        struct.pack_into("<Q", bad, 32, end)
        for i, h in enumerate(heads):
            if h[0] == 6:
                struct.pack_into("<QQQQQ", bad, start+56*i+8, end, loads[-1][3]+loads[-1][5], loads[-1][3]+loads[-1][5], size, size)
        bad[end:end+size] = bad[start:start+size]
        out["program headers far from the ELF header"] = bytes(bad)
    # In GNU ld's file, the first words of the next page are reserved for a loader.
    stop = code[3]+4096
    after = next((h for h in loads if h[3] == stop and h[2] == code[2]+4096), None)
    if after and not any(data[after[2]:after[2]+8]):
        bad = bytearray(data)
        struct.pack_into("<QQ", bad, u("<Q", data, 32)[0]+56*number+32, 4096, 4096)
        at = after[2]-6
        bad[at:at+10] = b"\xf3\x0f\x1e\xfa\xff\x25"+struct.pack("<i", used-(stop+4))
        bad[second+1:second+5] = place(second, stop-6)
        out["half of an entry in data"] = bytes(bad)
    return out


def relaxed(data):
    """Copies of a program that can move, in which an address is a number, or a number is a distance."""
    u = struct.unpack_from
    heads = [u("<IIQQQQQQ", data, u("<Q", data, 32)[0]+56*i) for i in range(u("<H", data, 56)[0])]
    code = next(h for h in heads if h[0] == 1 and h[1] & 1)
    entry = u("<Q", data, 24)[0]
    place = entry-code[3]+code[2]
    assert data[place:place+3] == b"\x48\x8d\x1d" and data[place+7:place+10] in (b"\x48\x8b\x0d", b"\x48\xc7\xc1")
    x = entry+7+u("<i", data, place+3)[0]
    return {"an address that doesn't move": data[:place]+b"\x48\xc7\xc3"+struct.pack("<i", x)+data[place+7:],
            "a number that moves": data[:place+7]+b"\x48\x8d\x0d"+struct.pack("<i", 0x1234-(entry+14))+data[place+14:]}


def numbered(data):
    """A copy of a program that can move, in which a call to a number is a distance."""
    u = struct.unpack_from
    heads = [u("<IIQQQQQQ", data, u("<Q", data, 32)[0]+56*i) for i in range(u("<H", data, 56)[0])]
    code = next(h for h in heads if h[0] == 1 and h[1] & 1)
    place = data.index(b"\xff\x15", code[2])
    return {"a call to a number that moves": data[:place]+b"\x67\xe8"+struct.pack("<i", 0x1234-(place-code[2]+code[3]+6))+data[place+6:]}


def link(job):
    root, linkers, checker, compiler, (name, sources, flags, extra) = job
    folder = root/f"{Path(compiler).name}-{name}"
    folder.mkdir()
    driver = {"gcc": "g++", "clang": "clang++"}[compiler] if any(s.endswith(".cc") for s in sources) else compiler
    objects = []
    for source, text in sources.items():
        (folder/source).write_text(text)
        if source.endswith(".ld"):
            continue
        subprocess.run([driver, "-w", *fitted(driver, flags), "-c", source], cwd=folder, check=True)
        objects.append(str(folder/source.rsplit(".", 1)[0])+".o")
    # Removing PT_GNU_RELRO must violate the command even when only the linker
    # enables RELRO by default. Leave any explicit fixture override last.
    args = driver_arguments(driver, *objects, "-Wl,-z,relro", *extra, "-o", "out")
    at = args.index("-o")
    del args[at:at+2]
    out = []
    for lld in (False, True):
        files = []
        for label, command in linkers.items():
            if label.startswith("lld") != lld:
                continue
            p = subprocess.run([*command, *args, f"-Map={folder/label}.map", "-o", folder/label], cwd=folder, text=True, capture_output=True)
            if p.returncode:
                out.append((name, compiler, label, "refused by the linker: "+p.stderr.strip().splitlines()[0].rsplit(": ", 1)[-1][:150]))
            else:
                files.append(folder/label)
                (folder/f"{label}.parts").write_text(parts((folder/f"{label}.map").read_text(errors="replace")))
        flavor = ["--flavor=ld.lld"] if lld else []

        def check(*paths):
            return subprocess.run([checker, *paths, "--", *flavor, *args], cwd=folder, text=True, capture_output=True)
        # The statement itself has to refuse a damaged copy, at the places of the good file.
        for f in files:
            broken = []
            good, program = f.read_bytes(), MODES.get(name.split("-", 1)[-1], ["-shared"]) != ["-shared"]
            more = {"aimed": aimed, "called": called, "numbered": numbered, "relaxed": relaxed, "twins": twins}.get(name.split("-")[0], lambda _: {})
            for part, data in {**damages(good, program), **more(good)}.items():
                broken.append(folder/f"damaged {part} {f.name}")
                broken[-1].write_bytes(data)
            p = check("--copies", f, *broken)
            rows = p.stdout.splitlines()
            if len(rows) != len(broken):
                out.append((name, compiler, "checker", (p.stderr or p.stdout).strip()[:300]))
            for row in rows:
                if os.environ.get("SHOW"):
                    print(name, compiler, row.split("/")[-1])
                if row.startswith("means") != ("one entry for two names" in row):
                    out.append((name, compiler, "checker", ("accepts " if row.startswith("means") else "refuses ")+row.split("/damaged ")[-1]))
        p = check(*files, "own")
        rows = p.stdout.splitlines()
        if not files and not any(row.startswith("means") for row in rows):
            out = [row for row in out if (row[2].startswith("lld")) != lld]
            out.append((name, compiler, "lld" if lld else "gnu", REFUSED))
            continue
        if len(rows) != len(files)+1:
            out.append((name, compiler, "checker", (p.stderr or p.stdout).strip()[:300]))
        for row in rows:
            verdict, rest = row.split(" ", 1)
            label = Path(rest.split(":")[0]).name+("-lld" if lld and rest.startswith("own") else "")
            out.append((name, compiler, label, "" if verdict == "means" else f"{verdict}: {rest.split(': ', 1)[-1]}"))
    return out


def misplaced(checker, folder):
    """A copied variable has the alignment that it has in its library. The library changes after the link, so the copy no longer fits."""
    folder.mkdir()
    for align in (8, 4096):
        words = "".join(f".globl {n}\n.type {n},@object\n.size {n},8\n" for n in "vw")
        note = '.section .note.GNU-stack,"",@progbits\n'
        run("as", "-o", folder/f"{align}.o", source=f"{words}.data\n.balign {align}\n.zero 64\nv: .quad 7\nw: .quad 8\n{note}")
        run("ld.bfd", "-shared", "-soname", "l.so", folder/f"{align}.o", "-o", folder/"l.so")
        run("as", "-o", folder/"m.o", source=f".globl _start\n_start: movl $w,%eax\nmovl $v,%eax\nret\n{note}")
        args = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"m.o", folder/"l.so"]
        run("ld.bfd", *args, "-o", folder/f"from{align}")
    p = subprocess.run([checker, folder/"from8", folder/"from4096", "--", *args], text=True, capture_output=True)
    return [row.split(" ")[0] for row in p.stdout.splitlines()] == ["differs", "means"]


def alone(linkers, checker, folder):
    """`-z unique` asks for a bit of its own in a library, and the last word counts. Without the option, the bit is wrong."""
    folder.mkdir()
    run("as", "-o", folder/"l.o", source='.globl f\nf: ret\n.section .note.GNU-stack,"",@progbits\n')
    options, wrong = {"unset": ["-z", "unique", "-z", "nounique"], "set": ["-z", "nounique", "-z", "unique"]}, []
    for who in ("gnu", "bald"):
        for made, how in options.items():
            run(*linkers[who], "-shared", *how, folder/"l.o", "-o", folder/f"{who}-{made}")
    for asked, how in options.items():
        files = [folder/f"{who}-{made}" for who in ("gnu", "bald") for made in options]
        p = subprocess.run([checker, *files, "--", "-shared", *how, folder/"l.o"], text=True, capture_output=True)
        for f, row in zip(files, p.stdout.splitlines(), strict=True):
            if row.startswith("means") != f.name.endswith(f"-{asked}"):
                wrong.append((asked, f.name, row))
    return wrong


def refuses(checker, folder, args, name, bad):
    """Whether the checker takes this file, but not with other bytes in it."""
    (folder/f"{name}-bad").write_bytes(bad)
    p = subprocess.run([checker, folder/name, folder/f"{name}-bad", "--", *args], text=True, capture_output=True)
    return [row.split(" ")[0] for row in p.stdout.splitlines()] == ["means", "differs"]


def details(linkers, checker, folder):
    """Mistakes that need a link of their own: a version that no library has, in a record that no relocation uses, an address for an optional function that
    nothing defines, a plain number that looks like an address, and a version of its own for a name that a library asks for."""
    folder.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    run("as", "-o", folder/"l.o", source=f".globl foo,bar\n.type foo,@function\n.type bar,@function\nfoo: ret\nbar: ret\n{note}")
    (folder/"map").write_text("V1 { foo; };\nV2 { bar; };\n")
    run("ld.bfd", "-shared", "-soname", "l.so", "--version-script", folder/"map", folder/"l.o", "-o", folder/"l.so")
    run("as", "-o", folder/"m.o", source=f".globl _start\n_start: call foo@PLT\nret\n{note}")
    wrong = []
    for who in ("gnu", "bald"):
        args = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-u", "bar", folder/"m.o", folder/"l.so"]
        run(*linkers[who], *args, "-Map", folder/"places", "-o", folder/f"version-{who}")
        for end in ("", "-bad"):
            (folder/f"version-{who}{end}.parts").write_text(parts((folder/"places").read_text()))
        data = bytearray((folder/f"version-{who}").read_bytes())
        # The name and its hash become those of V3.
        data[data.index(b"\0V2\0")+2] = ord("3")
        struct.pack_into("<I", data, data.index(struct.pack("<I", 0x592)), 0x593)
        if not refuses(checker, folder, args, f"version-{who}", data):
            wrong.append((who, "version"))
        # The address of an optional function that nothing defines. The program would call it.
        run("as", "-o", folder/"o.o", source=f".weak optional\n.globl _start\n_start: movq $optional,%rax\ntest %rax,%rax\nje 1f\ncall *%rax\n1: call foo@PLT\nret\n{note}")
        args = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"o.o", folder/"l.so"]
        run(*linkers[who], *args, "-o", folder/f"optional-{who}")
        data = bytearray((folder/f"optional-{who}").read_bytes())
        struct.pack_into("<I", data, data.index(b"\x48\xc7\xc0\0\0\0\0")+3, 0x1234)
        if not refuses(checker, folder, args, f"optional-{who}", data):
            wrong.append((who, "optional"))
        # The address of a library's function, in a row that glibc passes over. The library then has another address for it.
        run("as", "-o", folder/"a.o", source=f".globl _start\n_start: movq $foo,%rax\ncall *%rax\nret\n{note}")
        args = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"a.o", folder/"l.so"]
        run(*linkers[who], *args, "-o", folder/f"address-{who}")
        data = bytearray((folder/f"address-{who}").read_bytes())
        shown = subprocess.run(["readelf", "-SW", "--dyn-syms", folder/f"address-{who}"], text=True, capture_output=True, check=True).stdout
        at = int(re.search(r" \.dynsym +DYNSYM +\w+ (\w+)", shown)[1], 16)+24*int(re.search(r"^ *(\d+): .* UND foo", shown, re.M)[1])
        assert data[at+4:at+6] == b"\x12\0" and any(data[at+8:at+16])
        for i, new in ((4, 0x52), (4, 2), (5, 2)):
            bad = data[:]
            bad[at+i] = new
            if not refuses(checker, folder, args, f"address-{who}", bad):
                wrong.append((who, "address", i, new))
        # A library compares the address of a function, but its GOT word is filled like one for calls.
        run("as", "-o", folder/"g.o", source=f".globl get\nget: movq near@GOTPCREL(%rip),%rax\nret\n{note}")
        args = ["-shared", "-z", "undefs", "-z", "now", folder/"g.o"]
        run(*linkers[who], *args, "-o", folder/f"slot-{who}")
        data = bytearray((folder/f"slot-{who}").read_bytes())
        at = int(re.search(r" \.rela\.dyn +RELA +\w+ (\w+)", subprocess.run(["readelf", "-SW", folder/f"slot-{who}"], text=True, capture_output=True, check=True).stdout)[1], 16)
        assert struct.unpack_from("<I", data, at+8)[0] == 6
        struct.pack_into("<I", data, at+8, 7)
        if not refuses(checker, folder, args, f"slot-{who}", data):
            wrong.append((who, "slot"))
        args = ["-shared", "--defsym", "five=5", folder/"l.o"]
        run(*linkers[who], *args, "-o", folder/f"number-{who}")
        data = bytearray((folder/f"number-{who}").read_bytes())
        at = data.index(struct.pack("<HQ", 0xfff1, 5))
        struct.pack_into("<H", data, at, 1)
        if not refuses(checker, folder, args, f"number-{who}", data):
            wrong.append((who, "number"))
        # A name that the library asks for gets the library's own version, so the loader looks for the name with that version.
        run("as", "-o", folder/"p.o", source=f".globl foo\nfoo: jmp plain@PLT\n{note}")
        args = ["-shared", "-z", "undefs", "--version-script", folder/"map", folder/"p.o"]
        run(*linkers[who], *args, "-o", folder/f"own-{who}")
        data = bytearray((folder/f"own-{who}").read_bytes())
        shown = subprocess.run(["readelf", "-SW", "--dyn-syms", folder/f"own-{who}"], text=True, capture_output=True, check=True).stdout
        row = int(re.search(r"^ *(\d+): .* UND plain$", shown, re.M)[1])
        at = int(re.search(r" \.gnu\.version +VERSYM +\w+ (\w+)", shown)[1], 16)+2*row
        assert data[at:at+2] == b"\1\0"
        data[at] = 2
        if not refuses(checker, folder, args, f"own-{who}", data):
            wrong.append((who, "own version"))
    return wrong


def leftovers(linkers, checker, folder):
    """Requests that glibc refuses at the start, although nothing in the file needs them: a linker left them behind. The files have one object more than the
    command that they are checked against, so that its entry for the loader is such a request."""
    folder.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    assemble = lambda name, text: run("as", "-o", folder/f"{name}.o", source=text+note)
    pointer = lambda name: f".data\n.balign 8\n.quad {name}\n"
    assemble("b", ".globl g,k\n.type g,@function\n.type k,@function\ng: ret\nk: ret\n")
    (folder/"map").write_text("V1 { g; };\nV2 { k; };\n")
    run("ld.bfd", "-shared", "-soname", "b.so", "--version-script", folder/"map", folder/"b.o", "-o", folder/"b.so")
    assemble("old", ".globl old\n.type old,@function\nold: ret\n.symver old,x@V1\n.globl z\n.type z,@function\nz: ret\n")
    (folder/"old.map").write_text("V0 { z; };\nV1 { global: x; local: old; };\n")
    run("ld.bfd", "-shared", "-soname", "old.so", "--version-script", folder/"old.map", folder/"old.o", "-o", folder/"old.so")
    assemble("late", ".globl late\n.type late,@function\nlate: jmp x@PLT\n")
    run("ld.bfd", "-shared", "-soname", "late.so", folder/"late.o", "-o", folder/"late.so")
    assemble("two", ".globl one,two\n.type one,@function\n.type two,@function\none: ret\ntwo: ret\n.symver one,f@P1\n.symver two,f@@P2\n")
    (folder/"two.map").write_text("P1 { local: one; two; };\nP2 { global: f; } P1;\n")
    run("ld.bfd", "-shared", "-soname", "two.so", "--version-script", folder/"two.map", folder/"two.o", "-o", folder/"two.so")
    assemble("f", ".globl uses\nuses: call f@PLT\nret\n")
    assemble("old-f", ".weak before\n.symver before,f@P1\n.data\n.balign 8\n.quad before\n")
    assemble("a", ".globl a\na: call g@PLT\nret\n")
    assemble("k", pointer("k"))
    assemble("keep", ".globl keep\n"+pointer("x").replace(".quad", "keep: .quad"))
    assemble("kept", ".globl kept\n.symver y,x@V1\n"+pointer("y").replace(".quad", "kept: .quad"))
    # Section collection drops the only use of `x`.
    dead = '.globl _start\n_start: call {}@PLT\nret\n.section .text.dead,"ax",@progbits\n.quad x\n'
    assemble("m", dead.format("late"))
    assemble("n", dead.format("z"))
    program = ["-pie", "--gc-sections", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-z", "lazy"]
    rows = lambda f: {m[2]: int(m[1]) for m in re.finditer(r"^ *(\d+): .* (?:UND|\d+) ([^\s@]+)", subprocess.run(["readelf", "--dyn-syms", "-W", f], text=True, capture_output=True, check=True).stdout, re.M)}
    start = lambda f, name: int(re.search(rf" {re.escape(name)} +\w+ +\w+ (\w+)", subprocess.run(["readelf", "-SW", f], text=True, capture_output=True, check=True).stdout)[1], 16)
    wrong = []

    def judged(name, args, *copies):
        paths = []
        for n, data in enumerate(copies):
            paths.append(folder/f"{name}-{n}")
            paths[-1].write_bytes(data)
        p = subprocess.run([checker, "--copies", folder/name, *paths, "--", *args], text=True, capture_output=True)
        return [row.split(": ", 1)[1] if ": " in row else row.split(" ")[0] for row in p.stdout.splitlines()] or [p.stderr.strip()]

    for who in ("gnu", "bald"):
        def link(name, args, more):
            run(*linkers[who], *args, *more, f"-Map={folder/'places'}", "-o", folder/name)
            (folder/f"{name}.parts").write_text(parts((folder/"places").read_text()))
            return bytearray((folder/name).read_bytes()), rows(folder/name)

        # A version that the library has, but for another name.
        args = ["-shared", "--hash-style=gnu", folder/"a.o", folder/"b.so"]
        data, row = link(f"version-{who}", args, [folder/"k.o"])
        symbols, versions = start(folder/f"version-{who}", ".dynsym"), start(folder/f"version-{who}", ".gnu.version")
        data[symbols+24*row["k"]:symbols+24*row["k"]+4] = data[symbols+24*row["g"]:symbols+24*row["g"]+4]
        same = data[:]
        same[versions+2*row["k"]:versions+2*row["k"]+2] = data[versions+2*row["g"]:versions+2*row["g"]+2]
        if (got := judged(f"version-{who}", args, same, data)) != ["means", "dynamic symbols"]:
            wrong.append((who, "version", got))
        # A version with the mark for a hidden one. The loader ignores the mark, but other readers see a name without a version.
        marked = same[:]
        marked[versions+2*row["k"]+1] |= 0x80
        if (got := judged(f"version-{who}", args, marked)) != ["dynamic symbols"]:
            wrong.append((who, "mark", got))
        # One object needs the default version of a name, and another can do without an old one. Such a file is right.
        args = ["-shared", folder/"f.o", folder/"old-f.o", folder/"two.so"]
        run(*linkers[who], *args, "-o", folder/f"two-{who}")
        shown = subprocess.run([checker, folder/f"two-{who}", "--", *args], text=True, capture_output=True).stdout
        if not shown.startswith("means"):
            wrong.append((who, "two versions", shown))
        # The library that wants the name only calls it, perhaps never, and this entry needs it at the start.
        args = [*program, folder/"m.o", folder/"late.so", "--unresolved-symbols=ignore-in-shared-libs"]
        data, row = link(f"late-{who}", args, ["-u", "keep", folder/"keep.o", "--unresolved-symbols=ignore-all"])
        if (got := judged(f"late-{who}", args, data)) != ["dynamic symbols"]:
            wrong.append((who, "late", got))
        # The library has the name only with a hidden version, which a request without a version does not find.
        args = [*program, folder/"n.o", folder/"old.so"]
        data, row = link(f"hidden-{who}", args, ["-u", "kept", folder/"kept.o"])
        at = start(folder/f"hidden-{who}", ".gnu.version")+2*row["x"]
        data[at:at+2] = b"\1\0"
        if (got := judged(f"hidden-{who}", args, data)) != ["dynamic symbols"]:
            wrong.append((who, "hidden", got))
    return wrong


def limits(linkers, checker, folder):
    """A library defines the names of the limits of the image and of a section. Linkers then export their own ones, which nobody relies on."""
    folder.mkdir()
    names = ("end", "edata", "etext", "_etext", "__etext", "__executable_start", "__start_part", "__stop_part")
    data = "".join(f".globl {n}\n.type {n},@object\n.size {n},4\n{n}: .long 1\n" for n in names)
    note = '.section .note.GNU-stack,"",@progbits\n'
    run("as", "-o", folder/"l.o", source=f".globl f\nf: ret\n.data\n{data}{note}")
    run("ld.bfd", "-shared", "-soname", "l.so", folder/"l.o", "-o", folder/"l.so")
    run("as", "-o", folder/"m.o", source=f".globl _start\n_start: call f@PLT\nret\n.section part,\"aw\"\n.long 7\n{note}")
    links = [[*kind, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"m.o", folder/"l.so"] for kind in ([], ["-pie"], ["-shared"])]
    # A program with a loader has no list of resolvers to walk. It can use one end of it without the other.
    for end in ("start", "end"):
        run("as", "-o", folder/f"{end}.o", source=f".globl _start\n.type pick,@gnu_indirect_function\npick: lea f(%rip),%rax\nret\nf: ret\n"
            f"_start: call pick\nlea __rela_iplt_{end}(%rip),%rax\ncall far@PLT\nret\n{note}")
    run("as", "-o", folder/"far.o", source=f".globl far\nfar: ret\n{note}")
    run("ld.bfd", "-shared", "-soname", "far.so", folder/"far.o", "-o", folder/"far.so")
    ends = [["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/f"{end}.o", folder/"far.so"] for end in ("start", "end")]
    answers = {}
    for args in links+ends:
        for name, linker in linkers.items():
            if args in ends and name == "lld":
                continue  # LLD 18 crashes.
            run(*linker, *args, "-o", folder/name)
            p = subprocess.run([checker, folder/name, "--", *(["--flavor", "ld.lld"] if name.startswith("lld") else []), *args], text=True, capture_output=True)
            answers[name, " ".join(str(a) for a in args if a not in (folder/"l.so", folder/"far.so"))] = (p.stdout+p.stderr).strip()
    return {k: a for k, a in answers.items() if not a.startswith("means")}


def other_kinds(linkers, checker, folder):
    """A program and a library define the same name, one as a function and the other as data. GNU ld exports the program's definition only in some orders of the files,
    and LLD always. All are right, but a file has to export the name as soon as one library has it as the same kind or refers to it, or the command asks for it."""
    folder.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    bodies = {"data": ".data\n.globl v\n.type v,@object\n.size v,4\nv: .long 1\n", "code": ".globl v\n.type v,@function\nv: ret\n.size v,1\n", "common": ".comm v,4,4\n",
              "asks": ".data\n.quad v\n"}
    for name, body in bodies.items():
        run("as", "-o", folder/f"{name}.o", source=f".globl _start\n_start: call f@PLT\nret\n{body}{note}")
        if name != "common":
            run("as", "-o", folder/f"l-{name}.o", source=f".globl f\nf: ret\n{body}{note}")
            # All have the same name for the loader, so a file can be checked against another library than its own.
            (folder/name).mkdir()
            run("ld.bfd", "-shared", "-soname", "l.so", folder/f"l-{name}.o", "-o", folder/name/"l.so")
    (folder/"versions").write_text("V1 { global: *; };\n")
    (folder/"list").write_text("{ v; };\n")
    (folder/"version").mkdir()
    run("ld.bfd", "-shared", "-soname", "l.so", "--version-script", folder/"versions", folder/"l-code.o", "-o", folder/"version"/"l.so")
    loader, wrong, seen = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"], [], {}

    def judge(name, args):
        p = subprocess.run([checker, folder/name, "--", *(["--flavor", "ld.lld"] if name.startswith("lld") else []), *args], text=True, capture_output=True)
        return (p.stdout+p.stderr).strip()

    for own, library in ("data", "code"), ("code", "data"), ("common", "code"), ("data", "version"):
        # The others have no version, and a variable of a library replaces the tentative one.
        others = [] if library == "version" else ["asks"] if own == "common" else [own, "asks"]
        for kind in ([], ["-pie"], ["--gc-sections"]):
            for first in True, False:
                files = lambda other: [folder/f"{own}.o", folder/other/"l.so"][::1 if first else -1]
                for name, linker in linkers.items():
                    args = [*kind, *loader, *files(library)]
                    run(*linker, *args, f"-Map={folder/'map'}", "-o", folder/name)
                    # With --gc-sections, a file can keep the section because it exports the name.
                    (folder/f"{name}.parts").write_text(parts((folder/"map").read_text()))
                    if not (answer := judge(name, args)).startswith("means"):
                        wrong.append((name, args, answer))
                    names = subprocess.run(["readelf", "--dyn-syms", "-W", folder/name], text=True, capture_output=True, check=True).stdout
                    exported = re.search(r" (?!UND)\S+ v$", names, re.M) is not None
                    seen.setdefault((own, library, first), {})[name] = exported
                    # Here others have to find the name.
                    for more in [*([*kind, *loader, *files(x)] for x in others), [*args, "--dynamic-list", folder/"list"]]:
                        answer = judge(name, more)
                        if not exported and not (answer.startswith("differs") and answer.endswith(": exports")):
                            wrong.append((name, more, "a missing export: "+answer))
                        if exported and not answer.startswith("means"):
                            wrong.append((name, more, answer))
    for name in linkers:
        exported = {k for k, v in seen.items() if v[name]}
        lost = set() if name.startswith("lld") else {k for k in seen if k[2] or k[0] == "common" or k[1] == "version"}
        if exported != seen.keys()-lost:
            wrong.append((name, "exports the name for other files", sorted(exported)))
    return wrong


def exported_limits(linkers, checker, folder):
    """A program exports limits of the image or the ends of a section, and other files rely on their addresses. If the command asks for that, for example because a
    library refers to them, `exports` settles the address. A file can also have such a row that the command does not ask for. Then only `Case.bounded` does."""
    folder.mkdir()
    names = ("_end", "end", "_edata", "edata", "__bss_start", "_etext", "etext", "__etext", "__start_words", "__stop_words", "__executable_start")
    note = '.section .note.GNU-stack,"",@progbits\n'
    rest = f"""call f@PLT
ret
.section words,"aw"
.quad 2
.data
.quad 1
.bss
.skip 400
{note}"""
    # LLD refuses a program that hides `__executable_start` from a library that refers to it.
    for library, asked in ("plain", ()), ("gnu", names), ("lld", names[:-1]):
        run("as", "-o", folder/f"{library}.o", source=".globl f\nf: ret\n.data\n"+"".join(f".quad {n}\n" for n in asked)+note)
        run("ld.bfd", "-shared", "-soname", f"{library}.so", folder/f"{library}.o", "-o", folder/f"{library}.so")
    run("as", "-o", folder/"m.o", source=f".globl _start\n_start: {rest}")
    # LLD has no `__etext`.
    run("as", "-o", folder/"uses.o", source=".globl _start\n_start:\n"+"".join(f"mov {n}@GOTPCREL(%rip),%rax\n" for n in names)+".weak __etext\n"+rest)
    wrong, seen = [], {}

    def judged(name, out, words, condition):
        """The file is right, and no copy with another address for one of the names."""
        words = ["--", *(["--flavor", "ld.lld"] if name.startswith("lld") else []), *words]
        p = subprocess.run([checker, out, *words], text=True, capture_output=True)
        if not (p.stdout+p.stderr).strip().startswith("means"):
            wrong.append((out.name, (p.stdout+p.stderr).strip()))
            return
        data = out.read_bytes()
        headers = subprocess.run(["readelf", "-SW", out], text=True, capture_output=True, check=True).stdout
        table = int(re.search(r"\] \.dynsym +\S+ +[0-9a-f]+ ([0-9a-f]+)", headers)[1], 16)
        rows = subprocess.run(["readelf", "--dyn-syms", "-W", out], text=True, capture_output=True, check=True).stdout
        copies = []
        for row, section, symbol in re.findall(r"^ *(\d+): [0-9a-f]+ +\S+ \w+ +\w+ +\w+ +(\S+) (\S+)$", rows, re.M):
            if symbol not in names or section == "UND":
                continue
            at = table+24*int(row)+8
            damaged = folder/f"{out.name}-{symbol}"
            damaged.write_bytes(data[:at]+((int.from_bytes(data[at:at+8], "little")-4096) % 2**64).to_bytes(8, "little")+data[at+8:])
            copies.append(damaged)
            seen[condition, symbol] = seen.get((condition, symbol), 0)+1
        if copies:
            p = subprocess.run([checker, "--copies", out, *copies, *words], text=True, capture_output=True)
            answers = p.stdout.splitlines()
            if len(answers) != len(copies) or any(not a.startswith("differs") or a.rsplit(": ", 1)[-1] != condition for a in answers):
                wrong.append((out.name, p.stdout+p.stderr))

    for kind in ([], ["-pie"], ["-shared"]):
        for name, linker in linkers.items():
            words = [*kind, "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
            args = [*words, "-E", folder/"m.o", folder/f"{'lld' if name.startswith('lld') else 'gnu'}.so"]
            out = folder/f"{name}{''.join(kind)}"
            run(*linker, *args, "-o", out)
            judged(name, out, args, "exports")
            # A library exports all of its names anyway.
            if kind == ["-shared"]:
                continue
            args = [*words, "--no-export-dynamic", folder/"uses.o", folder/"plain.so"]
            out = folder/f"{name}{''.join(kind)}-more"
            run(*linker, *args, *(f"--export-dynamic-symbol={n}" for n in names), "-o", out)
            judged(name, out, args, "exported limits")
    require({s for c, s in seen if c == "exports"} == set(names), f"names that no linker exports for a library: {seen}")
    require({s for c, s in seen if c == "exported limits"} == set(names), f"names that no linker exports if asked: {seen}")
    return wrong


def parts(text):
    """The input sections of a map of GNU ld, Bald or LLD as the checker reads them: file, name, address and size."""
    if "Linker script and memory map" in text:
        rows = re.findall(r"^ (\S+)\s+0x([0-9a-f]+)\s+0x([0-9a-f]+) (\S.*)$", text[text.index("Linker script and memory map"):], re.M)
        rows = [(file, name, at, size) for name, at, size, file in rows]
    else:
        rows = re.findall(r"^\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S.*):\(([^()]+)\)$", text, re.M)
        rows = [(file, name, at, size) for at, size, file, name in rows]
    return "".join(f"{file}\t{name}\t{int(at, 16)}\t{int(size, 16)}\n" for file, name, at, size in rows)


SPARED = """.globl _start
.section .text._start,"ax",@progbits
_start: call used
lea table(%rip),%rax
ret
.section .text.used,"ax",@progbits
used: ret
.section .data.table,"aw",@progbits
table: .quad used
.section .text.pick,"ax",@progbits
.type pick,@gnu_indirect_function
pick: lea target(%rip),%rax
ret
.section .text.target,"ax",@progbits
target: call helper
ret
.section .text.helper,"ax",@progbits
helper: lea word(%rip),%rax
ret
.section .data.word,"aw",@progbits
word: .quad helper
.section .text.asks,"ax",@progbits
asks: call pick
ret
.section .note.GNU-stack,"",@progbits
"""


def spared(checker, folder):
    """A file has sections that --gc-sections could remove, and the loader calls a function in one of them. They have to be right, with all that
    they refer to. This links without the option and asks about the command with it."""
    folder.mkdir()
    run("as", "-o", folder/"m.o", source=SPARED)
    args = ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", folder/"m.o"]
    run("ld.bfd", *args, f"-Map={folder/'map'}", "-o", folder/"whole")
    (folder/"whole.parts").write_text(parts((folder/"map").read_text()))
    where = {name: int(at) for _, name, at, _ in (line.split("\t") for line in (folder/"whole.parts").read_text().splitlines())}
    data = (folder/"whole").read_bytes()
    phoff, = struct.unpack_from("<Q", data, 32)
    heads = [struct.unpack_from("<IIQQQQQQ", data, phoff+56*i) for i in range(struct.unpack_from("<H", data, 56)[0])]
    bad = []
    # The resolver's reference, a call in what it returns, and a reference in the function that this calls.
    for name, step in ((".text.pick", 3), (".text.target", 1), (".text.helper", 3)):
        at = where[name]+step
        out = bytearray(data)
        out[next(at-h[3]+h[2] for h in heads if h[0] == 1 and h[3] <= at < h[3]+h[5])] ^= 1
        (folder/f"bad{name}").write_bytes(out)
        bad.append(folder/f"bad{name}")
    ask = lambda *words: subprocess.run([checker, *words], text=True, capture_output=True).stdout
    good = ask(folder/"whole", "--", "--gc-sections", *args)
    worse = ask("--copies", folder/"whole", *bad, "--", "--gc-sections", *args).splitlines()
    # Without a map the sections are not known, so nothing explains the resolver.
    (folder/"whole.parts").unlink()
    return good.startswith("means") and len(worse) == 3 and all(row.startswith("differs") for row in worse) and \
        not ask(folder/"whole", "--", "--gc-sections", *args).startswith("means")


def shown(linkers, checker, folder):
    """Rows of exported names. A constant in a section that linkers divide is right, although the loader may bind its name to another file. The row of an
    indirect function must not say that its address stays when the file moves."""
    folder.mkdir()
    note = '.section .note.GNU-stack,"",@progbits\n'
    constant = '.globl k,get\n.type k,@object\n.type get,@function\n.size k,8\nget: mov k@GOTPCREL(%rip),%rax\nret\n.section .rodata.cst8,"aM",@progbits,8\n.balign 8\nk: .quad 5\n.quad 6\n'
    choice = ".globl f\n.type f,@gnu_indirect_function\nf: lea own(%rip),%rax\nret\nown: ret\n"
    wrong = []
    for name, letter, text, options in (("constant", "k", constant, []), ("choice", "f", choice, ["-Bsymbolic"])):
        run("as", "-o", folder/f"{name}.o", source=text+note)
        args = ["-shared", *options, folder/f"{name}.o"]
        for who, linker in linkers.items():
            good, bad = folder/f"{name}-{who}", folder/f"{name}-{who}-bad"
            run(*linker, *args, "-o", good)
            symbols = subprocess.run(["readelf", "--dyn-syms", "-W", good], text=True, capture_output=True, check=True).stdout
            row = int(re.search(rf"^ *(\d+): .* {letter}$", symbols, re.M)[1])
            sections = subprocess.run(["readelf", "-SW", good], text=True, capture_output=True, check=True).stdout
            data = bytearray(good.read_bytes())
            # The row leads to the bytes behind the definition: another constant, or the middle of a function.
            other, moved = folder/f"{name}-{who}-other", bytearray(data)
            at = int(re.search(r" \.dynsym +\w+ +\w+ (\w+)", sections)[1], 16)+24*row+6
            data[at:at+2] = b"\xf1\xff"
            bad.write_bytes(data)
            moved[at+2:at+10] = (int.from_bytes(moved[at+2:at+10], "little")+8).to_bytes(8, "little")
            other.write_bytes(moved)
            p = subprocess.run([checker, "--copies", good, good, bad, other, "--", *(["--flavor", "ld.lld"] if who.startswith("lld") else []), *args], text=True, capture_output=True)
            answers = p.stdout.splitlines()
            if len(answers) != 3 or not answers[0].startswith("means") or not all(a.endswith(": exports") for a in answers[1:]):
                wrong.append((who, name, p.stdout+p.stderr))
    return wrong


def divided(linkers, checker, where):
    """The claim leaves out a program at a fixed address that has an optional name in a word of its data and also in the GOT."""
    where.mkdir()
    start = ".globl _start\n.weak maybe\n_start: {}\nlea word(%rip),%rdx\nret\n.data\nword: .quad {}\n"
    both = "mov maybe@GOTPCREL(%rip),%rax"
    for name, code in {"both": start.format(both, "maybe"), "word": start.format("nop", "maybe"), "table": start.format(both, 5), "library": ".globl maybe\n.type maybe,@function\nmaybe: ret\n",
                       "other": ".globl other\nother: ret\n"}.items():
        subprocess.run(["as", "-", "-o", where/f"{name}.o"], input=code, text=True, check=True)
    for name in ("library", "other"):
        subprocess.run([*linkers["gnu"], "-shared", f"{name}.o", "-soname", f"{name}.so", "-o", f"{name}.so"], cwd=where, check=True)
    load = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]
    links = {"both": ([*load, "both.o", "other.so"], 3), "a word alone": ([*load, "word.o", "other.so"], 0), "the GOT alone": ([*load, "table.o", "other.so"], 0),
             "it moves": (["-pie", *load, "both.o", "other.so"], 0), "a library has it": ([*load, "both.o", "library.so"], 0)}
    wrong = []
    for name, (args, status) in links.items():
        files = [label for label in ("gnu", "bald") if label in linkers]
        for label in files:
            subprocess.run([*linkers[label], *args, "-o", label], cwd=where, check=True)
        p = subprocess.run([checker, *files, "own", "--", *args], cwd=where, text=True, capture_output=True)
        if p.returncode != status or status and "an optional name in data and in the GOT" not in p.stdout:
            wrong.append((name, p.returncode, p.stdout))
    return wrong


def direct(linkers, checker, where):
    """Linkers change more instructions around a word of the GOT than those of 64 bits below 2 GiB: operations on 32 bits, whose operand can have an address below 4 GiB, and with
    relocations of the old kind also loads of 32 bits, and loads behind bytes with which they could be a store of AVX-512. The programs check the addresses themselves.
    An access to a thread-local variable can also be the last code of a segment, if nothing gets there."""
    where.mkdir()
    rest = "cmp %rbx, %rax\njne 1f\nmov (%rax), %edi\n1: mov $60, %eax\nsyscall\n.section .rodata\n.globl x\nx: .long 0\n.section .note.GNU-stack,\"\",@progbits\n"
    start = ".globl _start\n_start: mov $1, %edi\n"
    variable = ".section .tbss,\"awT\",@nobits\n.globl t\nt: .quad 0\n.section .note.GNU-stack,\"\",@progbits\n"
    programs = {
        "ending": (".globl _start\n_start: mov $60, %eax\nxor %edi, %edi\nsyscall\nmov t@GOTTPOFF(%rip), %rax\n"+variable, []),
        # `mov` and `cmp` get a number, also behind a prefix.
        "high": (start+"mov x@GOTPCREL(%rip), %eax\nmov x@GOTPCREL(%rip), %r9d\ncmp x@GOTPCREL(%rip), %eax\njne 1f\nmov %r9, %rbx\n"+rest, []),
        "old": (start+"lea x(%rip), %rbx\nmov x@GOTPCREL(%rip), %eax\n"+rest, ["-mrelax-relocations=no"]),
        "lookalike": (start+"lea x(%rip), %rbx\nmov $0x7df26200, %ecx\nmov x@GOTPCREL(%rip), %rax\n"+rest, ["-mrelax-relocations=no"])}
    wrong = []
    for name, (code, flags) in programs.items():
        run("as", *flags, "-", "-o", where/f"{name}.o", source=code)
        for label, linker in linkers.items():
            high = ["--image-base=0x80000000"] if label.startswith("lld") else ["-Ttext-segment=0x80000000"]
            args = [*(high if name == "high" else []), where/f"{name}.o"]
            good = where/f"{name}-{label}"
            run(*linker, *args, "-o", good)
            subprocess.run([good], check=True)
            data = good.read_bytes()
            text = int(re.search(r"\] \.text +\w+ +\S+ (\S+)", run("readelf", "-SW", good))[1], 16)
            # The first instruction loads 1 into `edi`. The changed one is the next, or it is behind an address or also behind a number.
            at = text+{"ending": 9, "high": 5, "old": 12, "lookalike": 17}[name]
            prefix = name in ("ending", "lookalike")
            changes = [("another address", at+(3 if prefix else 2), 16), ("another instruction", at+prefix, 1)]
            if name == "high":
                changes.append(("another register", at+1, 1))
            copies = []
            for what, place, bit in changes:
                bad = bytearray(data)
                bad[place] ^= bit
                copies.append(where/f"{name}-{label}-{what.replace(' ', '-')}")
                copies[-1].write_bytes(bad)
            p = subprocess.run([checker, "--copies", good, good, *copies, "--", *(["--flavor", "ld.lld"] if label.startswith("lld") else []), *args], text=True, capture_output=True)
            answers = p.stdout.splitlines()
            if len(answers) != len(copies)+1 or not answers[0].startswith("means") or not all(a.startswith("differs") for a in answers[1:]):
                wrong.append((name, label, p.stdout+p.stderr))
    return wrong


def memory_scripts(checker, where):
    """Check the actual load coordinates and padding at the good file's places."""
    where.mkdir()
    obj = where/"start.o"
    run("as", "-o", obj, source=""".globl _start
_start:
  mov $60,%eax
  xor %edi,%edi
  syscall
  .quad first, second
.section .payload,"aw"
first: .byte 0x42
.section .aligned,"aw"
.balign 8
second: .byte 0x99
.section .note.GNU-stack,"",@progbits
""")
    region = """ENTRY(_start)
MEMORY {
  ROM (rx) : ORIGIN = 0x400000, LENGTH = 0x2000
  RAM (rw) : ORIGIN = 0x600000, LENGTH = 0x100
}
PHDRS {
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  data PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .text ORIGIN(ROM) + SIZEOF_HEADERS : { *(.text) } >ROM :code
  .data : { *(.payload) . += 3; FILL(0xcafe) *(.aligned) } >RAM AT>ROM :data =0x1234
  .tail : { LONG(LOADADDR(.data)) } >RAM AT>ROM
  ASSERT(ADDR(.data) == ORIGIN(RAM), "bad VMA")
  ASSERT(LOADADDR(.tail) == LOADADDR(.data) + SIZEOF(.data), "bad LMA")
}
"""
    explicit = region.replace(" AT>ROM", "").replace(".data : {", ".data : AT(0x500000) {").replace(
        ".tail : {", ".tail : AT(LOADADDR(.data) + SIZEOF(.data)) {")
    for name, text in [("region", region), ("explicit", explicit)]:
        script, good = where/(name+".ld"), where/name
        script.write_text(text)
        args = ["-static", "-T", script, obj]
        run("ld.bfd", *args, "-o", good)
        run(checker, good, "own", "--", *args)
        b = good.read_bytes()
        # Second ELF64 program header, the LOAD containing .data and .tail.
        ph = struct.unpack_from("<Q", b, 32)[0] + 56
        pos = struct.unpack_from("<Q", b, ph+8)[0]
        require(b[pos:pos+9] == bytes.fromhex("42 12 34 12 ca fe ca fe 99"), "unexpected GNU ld fills")
        copies = []
        for fault, offset in [("placement", ph+16+1), ("flags", ph+4), ("physical", ph+24),
                              ("extent", ph+40), ("trailer", pos+3), ("alignment", pos+6), ("loadaddr", pos+9)]:
            changed = bytearray(b)
            changed[offset] ^= 2 if fault in ("flags", "extent") else 1
            path = where/fault
            path.write_bytes(changed)
            copies.append(path)
        p = subprocess.run([checker, "--copies", good, *copies, "--", *args], text=True, capture_output=True, timeout=60)
        require(p.returncode == 1 and len(p.stdout.splitlines()) == len(copies) and
                all(line.startswith(f"differs {path}:") and "script" in line for line, path in zip(p.stdout.splitlines(), copies)),
                (name, p.stdout, p.stderr))


def other_runs(linkers, checker, where):
    """The statement about linker scripts itself refuses these, not only the search for a run: other scripts, for which we try all small runs, and changed records."""
    where.mkdir()
    head = "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text .text.*) }"
    data = " . = ALIGN(0x1000); .data : { "
    texts = {"tentative": ".globl _start\n_start: lea pool(%rip),%rax\nlea v(%rip),%rdx\nret\n.data\nv: .quad 5\n.comm pool,16,16\n",
             "constant": '.globl _start\n_start: lea s(%rip),%rcx\nlea v(%rip),%rdx\nret\n.data\nv: .quad 5\n.section .rodata.str1.1,"aMS",@progbits,1\ns: .string "hello"\n',
             "record": ".globl _start\n.cfi_startproc\n_start: nop\nret\n.cfi_endproc\n"}
    for name, text in texts.items():
        run("as", "-", "-o", where/f"{name}.o", source=text)
    end = " .bss : { *(.bss) *(COMMON) } _end = .;"
    scripts = {"tentative": head+data+"*(.data) }"+end+" }", "constant": head+" .rodata : { *(.rodata.*) }"+data+"*(.data) } }"}
    # Each script, and whether the file of the first one is also a run of it.
    others = {"tentative": [(scripts["tentative"], True), (head+data+"*(.data) *(COMMON) } .bss : { *(.bss) } _end = .; }", True),
                            (head+data+"*(COMMON) *(.data) } .bss : { *(.bss) } _end = .; }", False),
                            # Only an invented empty section could make this true.
                            (head+data+"*(.data) }"+end+' ASSERT(SIZEOF(.text) == 0, "no") }', False)],
              "constant": [(scripts["constant"], True), (head+" .rodata : { *(.rodata) }"+data+"*(.data) *(.rodata.*) } }", False)]}
    wrong = []
    for label in [label for label in ("gnu", "bald") if label in linkers]:
        for name, script in scripts.items():
            (where/"first.ld").write_text(script)
            run(*linkers[label], "-T", where/"first.ld", where/f"{name}.o", "-o", where/"file")
            for other, right in others[name]:
                (where/"other.ld").write_text(other)
                p = subprocess.run([checker, "--runs", where/"other.ld", where/"file", "--", "-T", where/"first.ld", where/f"{name}.o"], text=True, capture_output=True)
                found = re.match(r"(\d+) of \d+ runs accepted", p.stdout)
                if not found or (found[1] != "0") != right:
                    wrong.append((label, other, p.stdout+p.stderr))
        # A script that doesn't keep the records with --gc-sections allows that they are missing, not that they are wrong.
        records = head+" .eh_frame_hdr : { *(.eh_frame_hdr) } .eh_frame : { FRAMES } }"
        args = ["-e", "_start", "--gc-sections", "--eh-frame-hdr", "-T", where/"first.ld", where/"record.o"]
        (where/"first.ld").write_text(records.replace("FRAMES", "KEEP(*(.eh_frame))"))
        run(*linkers[label], *args, "-o", where/"file")
        (where/"first.ld").write_text(records.replace("FRAMES", "*(.eh_frame)"))
        data_ = bytearray((where/"file").read_bytes())
        row = re.search(r"\] \.eh_frame +\w+ +\S+ (\S+)", run("readelf", "-SW", where/"file"))
        at = int(row[1], 16)
        data_[at+4+int.from_bytes(data_[at:at+4], "little")+8] ^= 1
        (where/"changed").write_bytes(data_)
        p = subprocess.run([checker, "--copies", where/"file", where/"file", where/"changed", "--", *args], text=True, capture_output=True)
        if p.stdout.splitlines() != [f"means {where/'file'}", f"differs {where/'changed'}: unwinding"]:
            wrong.append((label, "records", p.stdout+p.stderr))
    return wrong


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker", type=Path, help="the compiled SystemLinkMeaningMain")
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    args = parser.parse_args()
    checker = args.checker.resolve()
    linkers = {"gnu": [shutil.which("ld.bfd")], "lld": [shutil.which("ld.lld")]}
    if args.bald:
        bald = str(args.bald.resolve())
        linkers |= {"bald": [bald, "--flavor", "ld.bfd"], "lld-bald": [bald, "--flavor", "ld.lld"]}
    bad = 0
    with tempfile.TemporaryDirectory() as root:
        jobs = [(Path(root), linkers, checker, cc, case) for case in [*cases(), *scripted()] for cc in ("gcc", "clang") if case[0].startswith(tuple(args.only))]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for rows in pool.map(link, jobs):
                for name, compiler, label, problem in rows:
                    known = FAULTS.get((name, label))
                    print(f"{name:18} {compiler:6} {label:9} {problem or 'means'}{' as known' if known else ''}", flush=True)
                    bad += not problem.endswith(known) if known else bool(problem) and problem != REFUSED
        require(misplaced(checker, Path(root)/"misplaced"), "a copy with too little alignment is accepted")
        require(spared(checker, Path(root)/"spared"), "sections that the program does not need")
        wrong = alone(linkers, checker, Path(root)/"alone")
        require(not wrong, f"the bit of -z unique: {wrong}")
        wrong = details(linkers, checker, Path(root)/"details")
        require(not wrong, f"not only the right files are accepted: {wrong}")
        wrong = leftovers(linkers, checker, Path(root)/"leftovers")
        require(not wrong, f"requests that a loader refuses: {wrong}")
        wrong = limits(linkers, checker, Path(root)/"limits")
        require(not wrong, f"limits of the image: {wrong}")
        wrong = exported_limits(linkers, checker, Path(root)/"exported")
        require(not wrong, f"exported limits: {wrong}")
        wrong = other_kinds(linkers, checker, Path(root)/"kinds")
        require(not wrong, f"names of the other kind: {wrong}")
        wrong = shown(linkers, checker, Path(root)/"shown")
        require(not wrong, f"rows of exported names: {wrong}")
        wrong = divided(linkers, checker, Path(root)/"divided")
        require(not wrong, f"links that the claim leaves out: {wrong}")
        wrong = direct(linkers, checker, Path(root)/"direct")
        require(not wrong, f"instructions that do without a word of the GOT: {wrong}")
        memory_scripts(checker, Path(root)/"memory")
        wrong = other_runs(linkers, checker, Path(root)/"runs")
        require(not wrong, f"runs of other scripts: {wrong}")
    require(not bad, f"{bad} problems")


if __name__ == "__main__":
    main()
