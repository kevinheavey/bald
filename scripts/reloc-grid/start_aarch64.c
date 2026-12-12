/* aarch64 freestanding harness: calls the cell's observe(), prints "V <hex>"
 * and exits 0. Built twice: with STATIC_START it also sets up static TLS
 * (variant 1: TP, a 16-byte TCB rounded up to the TLS alignment, then the
 * block) and applies IRELATIVE records, as glibc's static start does. */
typedef unsigned long u64;
typedef unsigned char u8;
typedef u64 word;
extern word observe(void);

static long sys3(long n, long a, long b, long c) {
  register long x8 __asm__("x8") = n;
  register long x0 __asm__("x0") = a;
  register long x1 __asm__("x1") = b;
  register long x2 __asm__("x2") = c;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2) : "memory");
  return x0;
}

#ifdef STATIC_START
static char tlsbuf[1 << 16] __attribute__((aligned(4096)));

struct phdr { unsigned int type, flags; u64 off, vaddr, paddr, filesz, memsz, align; };

static void setup_static_tls(u64 phdr, u64 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u64 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u64 align = p[i].align ? p[i].align : 1;
    u64 tcb = (16 + align - 1) & ~(align - 1);
    u64 tp = ((u64)tlsbuf + 4095) & ~4095UL;
    u8 *dst = (u8 *)(tp + tcb);
    u8 *src = (u8 *)p[i].vaddr;
    for (u64 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u64 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    __asm__ volatile("msr tpidr_el0, %0" : : "r"(tp));
    return;
  }
}

enum { IRELATIVE = 1032, TYPE_MASK = 0xffffffff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 64, EXIT_NR = 93 };
#include "start.h"

__asm__(".globl _start\n.type _start,%function\n"
        "_start: mov x29, #0\n mov x30, #0\n mov x0, sp\n bl cmain\n b .\n");
