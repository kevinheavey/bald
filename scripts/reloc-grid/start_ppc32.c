/* ppc32 (secure PLT) freestanding harness: calls the cell's observe(),
 * prints "V <hex>" and exits 0. Built twice: with STATIC_START it also sets
 * up static TLS (variant 1: r2 points 0x7000 past the start of the block),
 * applies IRELATIVE records and provides the __tls_get_addr that general-
 * and local-dynamic code a static link keeps calls (module 1, DTP offsets
 * biased by 0x8000). */
typedef unsigned int u32;
typedef unsigned long long u64;
typedef unsigned char u8;
typedef u32 word;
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

static u32 tls_block;
struct phdr { u32 type, off, vaddr, paddr, filesz, memsz, flags, align; };

static void setup_static_tls(u32 phdr, u32 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u32 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u8 *dst = (u8 *)(((u32)tlsbuf + 4095) & ~4095UL);
    u8 *src = (u8 *)p[i].vaddr;
    for (u32 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u32 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    tls_block = (u32)dst;
    __asm__ volatile("addi 2, %0, 0x7000" : : "b"(dst));
    return;
  }
}

struct tls_index { u32 module, offset; };
void *__tls_get_addr(struct tls_index *ti) { return (void *)(tls_block + ti->offset + 0x8000); }

enum { IRELATIVE = 248, TYPE_MASK = 0xff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 4, EXIT_NR = 234 };
__attribute__((visibility("hidden"), used)) void cmain(word *sp);
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start:\n mr 3, 1\n clrrwi 1, 1, 4\n li 0, 0\n stwu 0, -32(1)\n"
        " bl cmain\n b .\n");
