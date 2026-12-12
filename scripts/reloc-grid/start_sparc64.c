/* sparc64 (SPARC V9) freestanding harness: calls the cell's observe(),
 * prints "V <hex>" and exits 0. Built twice: with STATIC_START it also sets
 * up static TLS (variant 2: %g7 at the end of the block, pointing at
 * itself), applies IRELATIVE records and provides the __tls_get_addr that
 * general- and local-dynamic code a static link keeps calls (module 1). */
typedef unsigned long u64;
typedef unsigned char u8;
typedef u64 word;
extern word observe(void);

static long sys3(long n, long a, long b, long c) {
  register long g1 __asm__("g1") = n;
  register long o0 __asm__("o0") = a;
  register long o1 __asm__("o1") = b;
  register long o2 __asm__("o2") = c;
  __asm__ volatile("ta 0x6d" : "+r"(o0) : "r"(g1), "r"(o1), "r"(o2) : "memory", "cc");
  return o0;
}

#ifdef STATIC_START
static char tlsbuf[1 << 16] __attribute__((aligned(4096)));
static u64 tls_block;

struct phdr { unsigned int type, flags; u64 off, vaddr, paddr, filesz, memsz, align; };

static void setup_static_tls(u64 phdr, u64 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u64 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u64 align = p[i].align ? p[i].align : 1;
    u64 size = (p[i].memsz + align - 1) & ~(align - 1);
    u64 tp = (((u64)tlsbuf + 4095) & ~4095UL) + 0x8000;
    u8 *dst = (u8 *)(tp - size);
    u8 *src = (u8 *)p[i].vaddr;
    for (u64 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u64 j = p[i].filesz; j < p[i].memsz; j++) dst[j] = 0;
    *(u64 *)tp = tp;
    tls_block = (u64)dst;
    __asm__ volatile("mov %0, %%g7" : : "r"(tp));
    return;
  }
}

struct tls_index { u64 module, offset; };
void *__tls_get_addr(struct tls_index *ti) { return (void *)(tls_block + ti->offset); }

enum { IRELATIVE = 249, TYPE_MASK = 0xff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 4, EXIT_NR = 188 };
__attribute__((visibility("hidden"), used)) void cmain(word *sp);
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start:\n clr %fp\n add %sp, 2175, %o0\n call cmain\n sub %sp, 64, %sp\n"
        " ta 5\n");
