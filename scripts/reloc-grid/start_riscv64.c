/* riscv64 freestanding harness: calls the cell's observe(), prints "V <hex>"
 * and exits 0. _start sets gp from __global_pointer$ (linkers relax to it).
 * Built twice: with STATIC_START it also sets up static TLS (variant 1, TP at
 * the block start), applies IRELATIVE records and provides the
 * __tls_get_addr that RISC-V general-dynamic code keeps calling in a static
 * link (module 1, offsets biased by 0x800). */
typedef unsigned long u64;
typedef unsigned char u8;
typedef u64 word;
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

struct phdr { unsigned int type, flags; u64 off, vaddr, paddr, filesz, memsz, align; };

static void setup_static_tls(u64 phdr, u64 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u64 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u8 *dst = (u8 *)(((u64)tlsbuf + 4095) & ~4095UL);
    u8 *src = (u8 *)p[i].vaddr;
    for (u64 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u64 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    __asm__ volatile("mv tp, %0" : : "r"(dst));
    return;
  }
}

struct tls_index { u64 module, offset; };
void *__tls_get_addr(struct tls_index *ti) {
  u8 *tp;
  __asm__("mv %0, tp" : "=r"(tp));
  return tp + ti->offset + 0x800;
}

enum { IRELATIVE = 58, TYPE_MASK = 0xffffffff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 64, EXIT_NR = 93 };
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start:\n.option push\n.option norelax\n lla gp, __global_pointer$\n.option pop\n"
        " mv a0, sp\n call cmain\n1: j 1b\n");
