
typedef unsigned long u64;
static long sys3(long n, long a, long b, long c) {
#if defined(__x86_64__)
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
  return r;
#elif defined(__aarch64__)
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
#elif defined(__riscv)
  register long a7 __asm__("a7") = n, a0 __asm__("a0") = a, a1 __asm__("a1") = b, a2 __asm__("a2") = c;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory");
  return a0;
#elif defined(__loongarch__)
  register long a7 __asm__("$a7") = n, a0 __asm__("$a0") = a, a1 __asm__("$a1") = b, a2 __asm__("$a2") = c;
  __asm__ volatile("syscall 0" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2)
                   : "memory", "$t0", "$t1", "$t2", "$t3", "$t4", "$t5", "$t6", "$t7", "$t8");
  return a0;
#elif defined(__powerpc64__)
  register long r0 __asm__("r0") = n, r3 __asm__("r3") = a, r4 __asm__("r4") = b, r5 __asm__("r5") = c;
  __asm__ volatile("sc" : "+r"(r3), "+r"(r0), "+r"(r4), "+r"(r5) :
                   : "cr0", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "memory");
  return r3;
#else
#error "no system call sequence for this target"
#endif
}
#if defined(__x86_64__)
enum { SYS_write = 1, SYS_exit = 60 };
#elif defined(__powerpc64__)
enum { SYS_write = 4, SYS_exit = 1 };
#else
enum { SYS_write = 64, SYS_exit = 93 };
#endif
void report(u64 value) { sys3(SYS_write, 1, (long)&value, 8); }
__attribute__((noreturn)) void finish(int code) { for (;;) sys3(SYS_exit, code, 0, 0); }
extern u64 compute(void);
#if defined(__x86_64__)
/* Entered with %rsp 16-byte aligned; C code expects the alignment a call
   leaves, so realign and call in. The other targets' entry state is what
   their C code expects already. */
__attribute__((noreturn, used)) static void start_c(void) { report(compute()); finish(42); }
__asm__(".pushsection .text\n.globl _start\n.type _start,@function\n_start:\n"
        "  xor %ebp, %ebp\n  and $-16, %rsp\n  call start_c\n  hlt\n.popsection\n");
#elif defined(__riscv)
/* The linker relaxes accesses near __global_pointer$ to gp-relative ones;
   startup code sets gp, outside relaxation itself. Weak: a script that
   defines no global pointer gets no such relaxation, and gp may stay 0. */
__attribute__((noreturn, used)) static void start_c(void) { report(compute()); finish(42); }
__asm__(".pushsection .text\n.globl _start\n.type _start,@function\n_start:\n"
        ".weak __global_pointer$\n"
        ".option push\n.option norelax\n  lla gp, __global_pointer$\n.option pop\n"
        "  call start_c\n.popsection\n");
#else
void _start(void) { report(compute()); finish(42); }
#endif
