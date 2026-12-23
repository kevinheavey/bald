/* A program without a C library. It relocates itself and sets up its own
   thread-local storage, as the startup code of a libc does. */
#include <elf.h>
#include <stddef.h>
#if defined __aarch64__
enum { WRITE = 64, EXIT = 93, RELATIVE = 1027, HEAD = 16, BIAS = 0 };
#define SET(p) __asm__ volatile("msr tpidr_el0, %0" :: "r"(p))
#define CALL(n, a, b, c) ({ register long x8 __asm__("x8") = n, x0 __asm__("x0") = (long)(a), \
    x1 __asm__("x1") = (long)(b), x2 __asm__("x2") = c; __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory"); x0; })
#elif defined __riscv
enum { WRITE = 64, EXIT = 93, RELATIVE = 3, HEAD = 0, BIAS = 0 };
#define SET(p) __asm__ volatile("mv tp, %0" :: "r"(p))
#define CALL(n, a, b, c) ({ register long a7 __asm__("a7") = n, a0 __asm__("a0") = (long)(a), \
    a1 __asm__("a1") = (long)(b), a2 __asm__("a2") = c; __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory"); a0; })
#elif defined __loongarch__
enum { WRITE = 64, EXIT = 93, RELATIVE = 3, HEAD = 0, BIAS = 0 };
#define SET(p) __asm__ volatile("move $tp, %0" :: "r"(p))
#define CALL(n, a, b, c) ({ register long a7 __asm__("a7") = n, a0 __asm__("a0") = (long)(a), \
    a1 __asm__("a1") = (long)(b), a2 __asm__("a2") = c; __asm__ volatile("syscall 0" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) \
    : "memory", "$t0", "$t1", "$t2", "$t3", "$t4", "$t5", "$t6", "$t7", "$t8"); a0; })
#else
enum { WRITE = 4, EXIT = 1, RELATIVE = 22, HEAD = 0, BIAS = 0x7000 };
#define SET(p) __asm__ volatile("mr 13, %0" :: "r"(p) : )
#define CALL(n, a, b, c) ({ register long r0 __asm__("r0") = n, r3 __asm__("r3") = (long)(a), \
    r4 __asm__("r4") = (long)(b), r5 __asm__("r5") = c; __asm__ volatile("sc" : "+r"(r0), "+r"(r3), "+r"(r4), "+r"(r5) \
    :: "memory", "cr0", "r6", "r7", "r8", "r9", "r10", "r11", "r12"); r3; })
#endif
#define HIDDEN __attribute__((visibility("hidden")))
extern HIDDEN const Elf64_Ehdr __ehdr_start;
extern HIDDEN Elf64_Dyn _DYNAMIC[];
extern void absent(void) __attribute__((weak));
__thread int first = 40, zero;
__thread long wide __attribute__((aligned(64))) = 2;
extern __thread int other;
int twice(int), number = 5;
static const char *words[] = {"self ", "relocated\n"};
int *pointer = &number, (*call)(int) = twice;
static char block[4096] __attribute__((aligned(4096)));
__attribute__((noinline)) static int body(void) {
    const char *base = (const char *)&__ehdr_start;
    const Elf64_Phdr *p = (const void *)(base + __ehdr_start.e_phoff);
    for (int i = 0; i < __ehdr_start.e_phnum; i++, p++) {
        if (p->p_type != PT_TLS) continue;
        const char *from = __ehdr_start.e_type == ET_DYN ? base + p->p_vaddr : (const char *)p->p_vaddr;
        long head = (HEAD + p->p_align - 1) / p->p_align * p->p_align;
        for (size_t n = 0; n < p->p_filesz; n++) ((volatile char *)block)[head + n] = from[n];
        SET(block + BIAS);
    }
    __asm__ volatile("" ::: "memory");
    if (absent) return 1;
    CALL(WRITE, 1, words[0], 5);
    CALL(WRITE, 1, words[1], 10);
    wide += other;
    return first + zero + (int)wide + call(*pointer) + (int)((long)&wide % 64) - 4;
}
#ifdef __PIE__
__attribute__((noinline)) static void relocate(void) {
    char *base = (char *)&__ehdr_start;
    long at = 0, size = 0;
    for (const Elf64_Dyn *d = _DYNAMIC; d->d_tag; d++) {
        if (d->d_tag == DT_RELA) at = d->d_un.d_val;
        if (d->d_tag == DT_RELASZ) size = d->d_un.d_val;
    }
    for (const Elf64_Rela *r = (void *)(base + at); size; size -= sizeof *r, r++)
        if (ELF64_R_TYPE(r->r_info) == RELATIVE) *(long *)(base + r->r_offset) = (long)base + r->r_addend;
        else CALL(EXIT, 99, 0, 0);
}
#endif
__attribute__((used)) static void run(void) {
#ifdef __PIE__
    relocate();
#endif
    int status = body();
    CALL(EXIT, status, 0, 0);
}
#if defined __riscv
__asm__(".globl _start\n_start: .option push\n.option norelax\nlla gp, __global_pointer$\n.option pop\ntail run");
#elif defined __powerpc64__
__asm__(".globl _start\n.type _start,@function\n_start:\n0: addis 2,12,.TOC.-0b@ha\naddi 2,2,.TOC.-0b@l\n.localentry _start,.-_start\n"
    "li 0,0\nstdu 0,-64(1)\nbl run\nnop");
#else
void _start(void) { run(); }
#endif
