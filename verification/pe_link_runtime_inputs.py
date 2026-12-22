"""Sources of the programs that pe_link_runtime.py links."""

import struct

RESOURCES = r"""
1 RCDATA { "hello" }
ZED RCDATA { "zed" }
abc RCDATA { "abc" }
7 MYTYPE { "x" }
STRINGTABLE { 1 "one" 2 "two" }
LANGUAGE 12, 1
1 RCDATA { "bonjour" }
"""

# Every shape of frame that compilers make for ordinary functions.
FUNCTIONS = r"""
extern int sink(int, ...);
extern double half(double);
int _fltused;
#define F __declspec(noinline)
F int leaf(int a) { return a * 3; }
F int one(int a) { return leaf(a) + sink(a); }
F int many(int a, int b, int c, int d) {
    int e = sink(a), f = sink(b), g = sink(c), h = sink(d), i = sink(e), j = sink(f);
    return a + b + c + d + e + f + g + h + i + j + sink(1);
}
F double floats(double a, double b, double c, double d) {
    double e = half(a), f = half(b), g = half(c);
    return a + b + c + d + e + f + g + half(1);
}
F int large(int n) { char b[70000]; volatile char *p = b; p[n] = 1; sink(0, b); return p[n]; }
F int early(int n) { if (n < 0) return leaf(1); int x = sink(n); if (x == 3) return sink(x) + 1; return x + sink(2); }
F int vary(int n, ...) {
    __builtin_va_list l;
    __builtin_va_start(l, n);
    int r = __builtin_va_arg(l, int) + sink(n);
    __builtin_va_end(l);
    return r;
}
F int dynamic(int n) { char *p = __builtin_alloca(n); sink(0, p); return p[0]; }
int entry(void) {
    return one(1) + many(1, 2, 3, 4) + (int)floats(1, 2, 3, 4) + large(5) + early(6) + vary(1, 2) + dynamic(9);
}
"""
FLOATS = r"""
int sink(int n, ...) { return n; }
double half(double d) { return d / 2; }
void __chkstk(void) {}
void _chkstk(void) {}
void _alloca_probe(void) {}
"""

# Answers questions from its input about the functions and resources that
# Windows finds in it. See wine() in pe_link_runtime.py.
CXX = r"""
#include <windows.h>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
struct Quiet { std::string s; ~Quiet() { if (s.empty()) std::puts("lost"); } };
__attribute__((noinline)) int fail(int n) {
    Quiet q{std::to_string(n)};
    if (n > 2) throw std::runtime_error("x" + q.s);
    return n;
}
static const wchar_t *key(const char *s, wchar_t *buffer) {
    if (*s >= '0' && *s <= '9') return MAKEINTRESOURCEW(std::atoi(s));
    std::mbstowcs(buffer, s, 64);
    return buffer;
}
int main() {
    try { fail(3); } catch (std::exception &e) { std::printf("caught %s\n", e.what()); }
    char *base = (char *)GetModuleHandleW(nullptr);
    char kind[64], name[64], query;
    while (std::scanf(" %c", &query) == 1) {
        if (query == 'f') {
            unsigned pc, start = 0, stop = 0;
            std::scanf("%u", &pc);
#ifdef _WIN64
            DWORD64 found;
            if (auto *row = RtlLookupFunctionEntry((DWORD64)base + pc, &found, nullptr))
                start = row->BeginAddress, stop = row->EndAddress;
#endif
            std::printf("f %u %u %u\n", pc, start, stop);
        } else {
            int language;
            unsigned address = 0, size = 0;
            wchar_t a[64], b[64];
            std::scanf("%63s %63s %d", kind, name, &language);
            if (HRSRC r = FindResourceExW(nullptr, key(kind, a), key(name, b), (WORD)language)) {
                address = (char *)LockResource(LoadResource(nullptr, r)) - base;
                size = SizeofResource(nullptr, r);
            }
            std::printf("r %s %s %d %u %u\n", kind, name, language, address, size);
        }
    }
}
"""


def config(width, fields):
    """A load configuration of 0x140 bytes with some fields set."""
    lines, at = [".long 0x140"], 4
    for offset, value in sorted(fields.items()):
        kind, size = value if isinstance(value, tuple) else (value, width)
        lines += [f".fill {offset - at}, 1, 0", f"{ {2: '.short', 4: '.long', 8: '.quad'}[size]} {kind}"]
        at = offset + size
    return "\n".join([*lines, f".fill {0x140 - at}, 1, 0"])


def tables(width, prefix, fields, ret):
    """The load configuration, TLS directory and guard tables of a program
    with the functions `handler`, `entry` and `other`, and the labels `jump`
    and `again` inside them."""
    word = ".quad" if width == 8 else ".long"
    p = prefix
    return f"""
.section .rdata,"dr"
.p2align 3
.globl {p}_load_config_used
{p}_load_config_used:
{config(width, fields)}
check: {word} {p}handler
dispatch: {word} {p}handler
.globl {p}_tls_used
{p}_tls_used:
 {word} tls_start, tls_end, {p}_tls_index, calls
 .long 16, 0x600000
calls: {word} callback, {p}entry, 0
.text
.p2align 2
callback: {ret}
.data
.p2align 3
.globl {p}__security_cookie
{p}__security_cookie: {word} 0x2b992ddf
.p2align 3
.globl {p}_tls_index
{p}_tls_index: .long 0
.section .tls,"dw"
.p2align 5
tls_start: .long 5, 6, 7
tls_end:
.section .gfids$y,"dr"
.symidx {p}handler
.symidx {p}entry
.symidx callback
.section .giats$y,"dr"
.symidx __imp_{p}Provided
.section .gljmp$y,"dr"
.symidx jump
.symidx again
.section .gehcont$y,"dr"
.symidx again
.symidx jump
.symidx {p}other
"""


FEATURES = """
.def @feat.00; .scl 3; .type 0; .endef
.globl @feat.00
.set @feat.00, %d
.text
"""
WIDE = {78: ("0x800", 2), 88: "__security_cookie", 112: "check", 120: "dispatch", 128: "__guard_fids_table",
        136: "__guard_fids_count", 144: ("__guard_flags", 4), 160: "__guard_iat_table", 168: "__guard_iat_count",
        176: "__guard_longjmp_table", 184: "__guard_longjmp_count", 264: "__guard_eh_cont_table",
        272: "__guard_eh_cont_count"}
NARROW = {54: ("0x800", 2), 60: "___security_cookie", 64: "___safe_se_handler_table", 68: "___safe_se_handler_count",
          72: "check", 76: "dispatch", 80: "___guard_fids_table", 84: "___guard_fids_count", 88: ("___guard_flags", 4),
          104: "___guard_iat_table", 108: "___guard_iat_count", 112: "___guard_longjmp_table",
          116: "___guard_longjmp_count", 164: "___guard_eh_cont_table", 168: "___guard_eh_cont_count"}

X64 = FEATURES % 0x4800 + r"""
.globl handler
handler:
 xorl %eax, %eax
 ret
.globl entry
.seh_proc entry
entry:
 pushq %rbp
 .seh_pushreg %rbp
 pushq %rbx
 .seh_pushreg %rbx
 subq $0x48, %rsp
 .seh_stackalloc 0x48
 leaq 0x20(%rsp), %rbp
 .seh_setframe %rbp, 0x20
 movq %rsi, 0x30(%rsp)
 .seh_savereg %rsi, 0x30
 movaps %xmm6, 0x20(%rsp)
 .seh_savexmm %xmm6, 0x20
 .seh_endprologue
 .seh_handler handler, @except, @unwind
 .seh_handlerdata
 .long 7
 .text
 nop
 call other
again: nop
jump: call *__imp_Provided(%rip)
 leaq 0x28(%rbp), %rsp
 popq %rbx
 popq %rbp
 ret
.seh_endproc
.globl other
.seh_proc other
other:
 subq $0x1000, %rsp
 .seh_stackalloc 0x1000
 subq $0x100000, %rsp
 .seh_stackalloc 0x100000
 movq %rdi, 0x90000(%rsp)
 .seh_savereg %rdi, 0x90000
 movaps %xmm7, 0x100000(%rsp)
 .seh_savexmm %xmm7, 0x100000
 .seh_endprologue
 nop
 ret
.seh_endproc
.seh_proc trap
trap:
 .seh_pushframe @code
 pushq %rax
 .seh_pushreg %rax
 .seh_endprologue
 iretq
.seh_endproc
# Chained parts with rows of their own, as MSVC writes them.
split:
 pushq %rbx
 nop
part:
 pushq %r12
 nop
rest:
 popq %r12
 popq %rbx
 ret
split_end:
.section .xdata,"dr"
.p2align 2
split_info: .byte 1, 1, 1, 0, 1, 0x30, 0, 0
part_info: .byte 0x21, 2, 1, 0, 2, 0xc0, 0, 0
 .rva split, part, split_info
rest_info: .byte 0x21, 0, 0, 0
 .rva part, rest, part_info
.section .pdata,"dr"
.p2align 2
 .rva split, part, split_info, part, rest, part_info, rest, split_end, rest_info
""" + tables(8, "", WIDE, "ret")

ARM64 = FEATURES % 0x4800 + r"""
.globl handler
.p2align 2
handler:
 mov w0, #0
 ret
.globl entry
.seh_proc entry
entry:
 stp x29, x30, [sp, #-96]!
 .seh_save_fplr_x 96
 stp x19, x20, [sp, #16]
 .seh_save_regp x19, 16
 str x21, [sp, #32]
 .seh_save_reg x21, 32
 stp d8, d9, [sp, #40]
 .seh_save_fregp d8, 40
 str d10, [sp, #56]
 .seh_save_freg d10, 56
 add x29, sp, #16
 .seh_add_fp 16
 nop
 .seh_nop
 .seh_endprologue
 bl other
again: nop
jump: cbz x0, 1f
 .seh_startepilogue
 ldp x19, x20, [sp, #16]
 .seh_save_regp x19, 16
 ldp x29, x30, [sp], #96
 .seh_save_fplr_x 96
 .seh_endepilogue
 ret
1: adrp x8, __imp_Provided
 ldr x8, [x8, :lo12:__imp_Provided]
 blr x8
 .seh_startepilogue
 ldr x21, [sp, #32]
 .seh_save_reg x21, 32
 ldp x29, x30, [sp], #96
 .seh_save_fplr_x 96
 .seh_endepilogue
 ret
 .seh_handler handler, @except, @unwind
 .seh_handlerdata
 .long 7
 .text
.seh_endproc
.globl other
.seh_proc other
other:
 pacibsp
 .seh_pac_sign_lr
 stp x19, x20, [sp, #-32]!
 .seh_save_r19r20_x 32
 stp x21, x30, [sp, #16]
 .seh_save_lrpair x21, 16
 sub sp, sp, #4080
 .seh_stackalloc 4080
 sub sp, sp, #1, lsl #12
 .seh_stackalloc 4096
 .seh_endprologue
 nop
 ret
.seh_endproc
.seh_proc trap
trap:
 .seh_pushframe
 stp x29, x30, [sp, #-16]!
 .seh_save_fplr_x 16
 mov x29, sp
 .seh_set_fp
 .seh_endprologue
 nop
.seh_endproc
""" + tables(8, "", WIDE, "ret")

I386 = FEATURES % 0x4801 + r"""
.globl _handler
.def _handler; .scl 2; .type 32; .endef
_handler:
 xorl %eax, %eax
 ret
.def second; .scl 3; .type 32; .endef
second: ret
.safeseh second
.safeseh _handler
.globl _entry
_entry:
 call _other
again: nop
jump: call *__imp__Provided
 ret
.globl _other
_other: ret
""" + tables(4, "_", NARROW, "ret")

# Version 2 records also describe the epilogues. LLVM 18 can neither write
# nor print them.
VERSION_2 = r"""
.text
.globl entry
entry:
 pushq %rbx
 nop
 popq %rbx
 ret
entry_end:
.section .xdata,"dr"
.p2align 2
info: .byte 2, 1, 3, 0, 1, 0x16, 0, 6, 1, 0x30, 0, 0
.section .pdata,"dr"
.p2align 2
 .rva entry, entry_end, info
"""
# A chained part inside the row of its function. LLVM 18 writes this for
# `.seh_startchained`. A search for `part` could find either row.
NESTED = r"""
.text
.globl entry
entry:
 pushq %rbx
part:
 pushq %r12
 popq %r12
part_end:
 popq %rbx
 ret
entry_end:
.section .xdata,"dr"
.p2align 2
info: .byte 1, 1, 1, 0, 1, 0x30, 0, 0
part_info: .byte 0x21, 2, 1, 0, 2, 0xc0, 0, 0
 .rva entry, entry_end, info
.section .pdata,"dr"
.p2align 2
 .rva entry, entry_end, info, part, part_end, part_info
"""


def named_resources(names):
    """A resource file with one RCDATA entry of each name."""
    header = struct.pack("<II4H", 0, 32, 0xffff, 0, 0xffff, 0) + bytes(16)
    out = [header]
    for name in names:
        ids = struct.pack("<HH", 0xffff, 10) + name.encode("utf-16-le") + b"\0\0"
        ids += bytes(-len(ids) % 4)
        out.append(struct.pack("<II", 4, len(ids) + 24) + ids + struct.pack("<IHHII", 0, 0x30, 1033, 0, 0) + b"data")
    return b"".join(out)
