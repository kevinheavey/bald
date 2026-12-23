/* Machine code that compilers seldom write, for each kind of operand that a
   linker fills in. */
int printf(const char *, ...);

int number = 5;
char bytes[8];
short words[4];
int longs[4];
int row[4] = {10, 20, 30, 40};
__attribute__((weak)) int replaceable = 6;
static int twice(int x) { return 2 * x; }
int (*volatile kept)(int) = twice;
int called(int x) { return x + 1; }

#ifdef __x86_64__
/* An immediate operand comes after the address that the linker fills in. */
static void immediates(void) {
    __asm__("movb $2, _bytes(%%rip)\n"
            "movw $0x203, _words(%%rip)\n"
            "movl $0x4050607, _longs(%%rip)\n"
            "movb $1, _bytes+1(%%rip)\n"
            "movw $0x1234, _words+2(%%rip)\n"
            "movl $0x12345678, _longs+4(%%rip)\n"
            "addl $3, _longs+4(%%rip)\n"
            "movb $7, L_private+3(%%rip)\n"
            "movl $0x01020304, L_private+4(%%rip)" ::: "memory", "cc");
}
__asm__(".data\n.p2align 3\nL_before: .quad 11\nL_private: .quad 0\nL_after: .quad 22\n"
        "_distance: .quad _row - _number\n_negative: .long _number - _row\n.text");
extern long distance;
extern int negative;

static long private(void) {
    long a, b, c;
    __asm__("movq L_private(%%rip), %0\nleaq L_after-16(%%rip), %1\nmovq (%1), %1\nmovq L_after(%%rip), %2"
            : "=r"(a), "=r"(b), "=r"(c));
    return a + b * 1000 + c;
}

/* A load of a cell becomes LEA, but nothing else that reads one can. */
static int cells(void) {
    int *a, *b, *c, *d = 0, result;
    int same;
    __asm__("movq _number@GOTPCREL(%%rip), %0\nmovq _row@GOTPCREL(%%rip), %%r12\nmovq %%r12, %1\n"
            "pushq _number@GOTPCREL(%%rip)\npopq %2\naddq _row@GOTPCREL(%%rip), %3\n"
            : "=r"(a), "=r"(b), "=r"(c), "+r"(d) :: "r12", "cc");
    __asm__("xorl %0, %0\ncmpq _number@GOTPCREL(%%rip), %1\nsete %b0" : "=&q"(same) : "r"(a) : "cc");
    __asm__("movl $41, %%edi\ncallq *_called@GOTPCREL(%%rip)\nmovl %%eax, %0" : "=r"(result)
            :: "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "cc", "memory");
    return *a + b[1] + *c + d[2] + same + result;
}
static int replaced(void) {
    int *a;
    __asm__("movq _replaceable@GOTPCREL(%%rip), %0" : "=r"(a));
    return *a;
}
#else
static void immediates(void) {
    bytes[0] = 2, words[0] = 0x203, longs[0] = 0x4050607, bytes[1] = 1, words[1] = 0x1234, longs[1] = 0x1234567b;
}
__asm__(".data\n.p2align 3\n_distance: .quad _row - _number\n_negative: .long _number - _row\n.text");
extern long distance;
extern int negative;

static long private(void) { return 0x0102030407000000 + 11022; }

static int cells(void) {
    int *a, *b;
    __asm__("adrp %0, _number@GOTPAGE\nldr %0, [%0, _number@GOTPAGEOFF]\n"
            "adrp %1, _row@PAGE\nadd %1, %1, _row@PAGEOFF" : "=&r"(a), "=&r"(b));
    return 2 * *a + b[1] + b[2] + 1 + called(41);
}
static int replaced(void) {
    int *a;
    __asm__("adrp %0, _replaceable@GOTPAGE\nldr %0, [%0, _replaceable@GOTPAGEOFF]" : "=&r"(a));
    return *a;
}
#endif

int main(void) {
    immediates();
    printf("%d %x %x %d %x %x %d\n", bytes[0], words[0], longs[0], bytes[1], words[1], longs[1], bytes[2] + words[2] + longs[2]);
    printf("%lx\n", private());
    printf("%d %d %d\n", cells(), replaced(), kept(8));
    printf("%d %d\n", (int *)((char *)&number + distance) == row, negative == -distance);
    return 0;
}
