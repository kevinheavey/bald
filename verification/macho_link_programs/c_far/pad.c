/* Four functions of 7 MB that nothing calls. */
#define PAD(name) \
    __asm__(".text\n.p2align 2\n.no_dead_strip _" name "\n_" name ": .space 0x700000")

PAD("a");
PAD("b");
PAD("c");
PAD("d");
