// Functions that call their argument, and their unwind records.
#ifdef __x86_64__
.macro caller name
.globl \name
.p2align 4
\name:
    pushq %rbp
    movq %rsp, %rbp
    callq *%rdi
    popq %rbp
    retq
.endm
#define SIZE 8
// The caller's frame is at %rbp+16. The return address and %rbp are below it.
#define RULES 16, 1, 0x10, 0x0c, 6, 16, 0x90, 1, 0x86, 2
#else
.macro caller name
.globl \name
.p2align 2
\name:
    stp x29, x30, [sp, #-16]!
    mov x29, sp
    blr x0
    ldp x29, x30, [sp], #16
    ret
.endm
#define SIZE 20
#define RULES 30, 1, 0x10, 0x0c, 29, 16, 0x9e, 1, 0x9d, 2
#endif

.macro record name
Lcie_\name:
    .long Lrecord_\name-Lcie_\name-4
    .long 0
    .byte 1
    .asciz "zR"
    .byte 1, 0x78, RULES
    .p2align 3
Lrecord_\name:
    .long Lend_\name-Lback_\name
Lback_\name:
    .long Lback_\name-Lcie_\name
    .quad \name-.
    .quad SIZE
    .byte 0
    .p2align 3
Lend_\name:
.endm
#define FRAMES .section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support
