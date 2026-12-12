/* x86-64 freestanding harness: sets up static TLS when there is no loader, calls
 * the cell's observe(), prints "V <hex>" and exits 0. */
typedef unsigned long u64;
typedef unsigned char u8;
typedef u64 word;
extern word observe(void);

static long sys3(long n, long a, long b, long c) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c) : "rcx", "r11", "memory");
  return r;
}

static char tlsbuf[1 << 16] __attribute__((aligned(4096)));

struct phdr { unsigned int type, flags; u64 off, vaddr, paddr, filesz, memsz, align; };

static void setup_static_tls(u64 phdr, u64 phnum) {
  struct phdr *p = (struct phdr *)phdr;
  for (u64 i = 0; i < phnum; i++) {
    if (p[i].type != 7) continue;
    u64 align = p[i].align ? p[i].align : 1;
    u64 size = (p[i].memsz + align - 1) & ~(align - 1);
    u64 start = ((u64)tlsbuf + 4095) & ~4095UL;
    u8 *dst = (u8 *)start;
    u8 *src = (u8 *)p[i].vaddr;
    for (u64 j = 0; j < p[i].filesz; j++) dst[j] = src[j];
    for (u64 j = p[i].filesz; j < size; j++) dst[j] = 0;
    u64 tp = start + size;
    *(u64 *)tp = tp;
    sys3(158, 0x1002, (long)tp, 0); /* arch_prctl(ARCH_SET_FS) */
    return;
  }
}

/* Calls a TLS descriptor (rax = descriptor); returns the TP offset. */
u64 tlsdesc_call(u64 *desc);
__asm__(".globl tlsdesc_call\n.type tlsdesc_call,@function\n"
        "tlsdesc_call: mov %rdi, %rax\n call *(%rax)\n ret\n");

static u64 tp(void) { u64 t; __asm__("mov %%fs:0, %0" : "=r"(t)); return t; }

/* Emulates one APX instruction at insn (the relocated field at insn+pfx)
 * after whatever the linker rewrote it to. mode: 0 = GOT/address, 1 = TP
 * offset (result is an address), 2 = TLS descriptor lea (result address). */
u64 apx_emul(u8 *insn, long pfx, long mode) {
  u8 op = insn[pfx - 2];
  u8 modrm = insn[pfx - 1];
  int disp = *(int *)(insn + pfx);
  /* field is the last 4 bytes: next ip = field + 4 for these forms */
  u8 *next = insn + pfx + 4;
  u64 v;
  if ((modrm & 0xc7) == 0x05) {      /* rip-relative memory operand */
    if (op == 0x8d) {                /* lea */
      if (mode == 2) return tp() + tlsdesc_call((u64 *)(next + disp));
      v = (u64)(next + disp);
    } else if (op == 0x8b || op == 0x03) { /* mov / add (dest starts 0) */
      v = *(u64 *)(next + disp);
    } else {
      return 0xbad00000000 | op;
    }
  } else if ((modrm & 0xc0) == 0xc0 && (op == 0xc7 || op == 0x81)) {
    v = (u64)(long)disp;             /* mov $imm / add $imm */
  } else {
    return 0xbad10000000 | (op << 8) | modrm;
  }
  return mode == 0 ? v : tp() + v;
}

#ifdef STATIC_START
/* Static executables: apply IRELATIVE records, as glibc's static start does. */
enum { IRELATIVE = 37, TYPE_MASK = 0xffffffff };
#include "iplt_rela.h"
#endif

enum { WRITE_NR = 1, EXIT_NR = 60 };
#include "start.h"

__asm__(".globl _start\n.type _start,@function\n"
        "_start: xor %ebp, %ebp\n mov %rsp, %rdi\n and $-16, %rsp\n call cmain\n hlt\n");
