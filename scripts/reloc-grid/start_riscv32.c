/* riscv32 (ilp32d) freestanding harness, start_riscv64.c at 32 bits (the
 * value prints zero-extended). The riscv64 one: */
/* riscv64 freestanding harness: calls the cell's observe(), prints "V <hex>"
 * and exits 0. _start sets gp from __global_pointer$ (linkers relax to it).
 * Built twice: with STATIC_START it also sets up static TLS (variant 1, TP at
 * the block start), applies IRELATIVE records and provides the
 * __tls_get_addr that RISC-V general-dynamic code keeps calling in a static
 * link (module 1, offsets biased by 0x800). */
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned char u8;
typedef u32 word;
extern word observe(void);

static long sys3(long n, long a, long b, long c) {
  register long a7 __asm__("a7") = n;
  register long a0 __asm__("a0") = a;
  register long a1 __asm__("a1") = b;
  register long a2 __asm__("a2") = c;
  __asm__ volatile("ecall" : "+r"(a0) : "r"(a7), "r"(a1), "r"(a2) : "memory");
  return a0;
}

#ifdef STATIC_START
static char tlsbuf[1 << 16] __attribute__((aligned(4096)));

struct phdr { u32 type, off, vaddr, paddr, filesz, memsz, flags, align; };

static void setup_static_tls(u32 phdr, u32 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u32 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u8 *dst = (u8 *)(((u32)tlsbuf + 4095) & ~4095U);
    u8 *src = (u8 *)p[i].vaddr;
    for (u32 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u32 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    __asm__ volatile("mv tp, %0" : : "r"(dst));
    return;
  }
}

struct tls_index { u32 module, offset; };
void *__tls_get_addr(struct tls_index *ti) {
  u8 *tp;
  __asm__("mv %0, tp" : "=r"(tp));
  return tp + ti->offset + 0x800;
}

enum { IRELATIVE = 58, TYPE_MASK = 0xff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 64, EXIT_NR = 93 };
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start:\n.option push\n.option norelax\n lla gp, __global_pointer$\n.option pop\n"
        " mv a0, sp\n call cmain\n1: j 1b\n");
