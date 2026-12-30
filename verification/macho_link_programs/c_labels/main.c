/* Offsets from a label of assembly, stated in pointers and instructions. They lead to the end of the label's string, where a
   string without a label follows in the object, or with INSIDE into that one. */
int printf(const char *, ...);

extern const char *const copies[];

#ifdef __x86_64__
#define ADDRESS(place) "leaq " place "(%rip), %rax\nretq\n"
#else
#define ADDRESS(place) "adrp x0, (" place ")@PAGE\nadd x0, x0, (" place ")@PAGEOFF\nret\n"
#endif

__asm__(".cstring\nl_base: .asciz \"abcdefg\"\n.asciz \"XYZ\"\n"
        ".section __DATA,__const\n.p2align 3\n.globl _labels\n_labels: .quad l_base, l_base+8, l_base+9, l_base+11\n"
        ".text\n.p2align 2\n.globl _end\n_end: " ADDRESS("l_base+8") ".p2align 2\n.globl _inside\n_inside: " ADDRESS("l_base+9"));
extern const char *const labels[];
extern const char *end(void), *inside(void);

int main(void) {
    printf("%s %d %d\n", labels[0], (int)(labels[1] - labels[0]), (int)(end() - labels[0]));
#ifdef INSIDE
    printf("%s %s %d\n", labels[2], inside(), *labels[3]);
#endif
    printf("%s\n", copies[1]);
    return 0;
}
