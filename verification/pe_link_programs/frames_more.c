#include "frames.h"
/* Saves xmm6 and up, which hold values over the call. */
int vectors(int n, Step next) {
    double a = n * 1.5, b = n * 2.5, c = n + .25;
    int r = next(n + 1);
    return r + (a * b + c == n * 1.5 * (n * 2.5) + (n + .25));
}
/* A frame register, since the stack pointer moves. */
int variable(int n, Step next) {
    volatile char *p = __builtin_alloca(n * 100 + 16);
    p[n] = 3;
    return next(n + 1) + p[n];
}
/* More than fits in the short form of an allocation. */
int large(int n, Step next) {
    volatile char big[600000];
    big[n] = 5;
    return next(n + 1) + big[n];
}
/* Its handler is named by the assembler and gets data of its own. */
__asm__(".text\n"
        ".globl assembled\n"
        ".def assembled; .scl 2; .type 32; .endef\n"
        ".seh_proc assembled\n"
        "assembled:\n"
        "pushq %rbx\n.seh_pushreg %rbx\n"
        "subq $48, %rsp\n.seh_stackalloc 48\n"
        "movq %rsi, 40(%rsp)\n.seh_savereg %rsi, 40\n"
        ".seh_endprologue\n"
        "movl $7, %ebx\n"
        "movq $-1, %rsi\n"
        "incl %ecx\n"
        "call *%rdx\n"
        "addl %ebx, %eax\n"
        "movq 40(%rsp), %rsi\n"
        "addq $48, %rsp\n"
        "popq %rbx\n"
        "ret\n"
        ".seh_handler watch, @except, @unwind\n"
        ".seh_handlerdata\n"
        ".long 1234\n"
        ".rva assembled\n"
        ".text\n"
        ".seh_endproc\n");
