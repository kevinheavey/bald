/* ppc64le (ELFv2) freestanding harness: calls the cell's observe(), prints
 * "V <hex>" and exits 0. _start computes r2 from its own address (.TOC.).
 * Built twice: with STATIC_START it also sets up static TLS (variant 1: r13
 * points 0x7000 past the start of the block) and applies IRELATIVE records,
 * as glibc's static start does. */
typedef unsigned long u64;
typedef unsigned char u8;
typedef u64 word;
extern word observe(void);

static long sys3(long n, long a, long b, long c) {
  register long r0 __asm__("r0") = n;
  register long r3 __asm__("r3") = a;
  register long r4 __asm__("r4") = b;
  register long r5 __asm__("r5") = c;
  __asm__ volatile("sc" : "+r"(r3), "+r"(r0), "+r"(r4), "+r"(r5)
                   : : "memory", "cr0", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "ctr");
  return r3;
}

#ifdef STATIC_START
static char tlsbuf[1 << 16] __attribute__((aligned(4096)));

struct phdr { unsigned int type, flags; u64 off, vaddr, paddr, filesz, memsz, align; };

static void setup_static_tls(u64 phdr, u64 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u64 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u8 *dst = (u8 *)(((u64)tlsbuf + 4095) & ~4095UL);
    u8 *src = (u8 *)p[i].vaddr;
    for (u64 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u64 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    __asm__ volatile("addi 13, %0, 0x7000" : : "b"(dst));
    return;
  }
}

enum { IRELATIVE = 248, TYPE_MASK = 0xffffffff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 4, EXIT_NR = 234 };
__attribute__((visibility("hidden"), used)) void cmain(word *sp);
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start:\n bcl 20, 31, 1f\n1: mflr 12\n addis 2, 12, (.TOC.-1b)@ha\n"
        " addi 2, 2, (.TOC.-1b)@l\n mr 3, 1\n clrrdi 1, 1, 4\n li 0, 0\n stdu 0, -64(1)\n"
        " bl cmain\n nop\n b .\n");
