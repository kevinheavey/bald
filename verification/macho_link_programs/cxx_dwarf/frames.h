#include <stdio.h>
// This instruction has no meaning here, but only DWARF can express it, so the
// assembler describes the whole function in __eh_frame.
#define DWARF asm(".cfi_escape 0x2e, 0x00")
struct Guard { const char *name; ~Guard() { printf("~%s\n", name); } };
int middle(int);
int bottom(int);
// Each file has a copy with a record of its own. The linker keeps one.
template <class T> [[gnu::noinline]] int shared(T n) {
    DWARF;
    Guard g{"shared"};
    return bottom(n) + 1;
}
