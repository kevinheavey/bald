#include <stdio.h>
/* Newer compilers call methods through stubs that the linker makes. They pass the selector. */
int one(void *, void *, int, int) __asm__("_objc_msgSend$one:two:");
int plain(void *) __asm__("_objc_msgSend$plain");
int again(void *, void *, int, int) __asm__("_objc_msgSend$one:two:");
int unused(void *) __asm__("_objc_msgSend$unused");
extern int other(void *);
int never(void *p) { return unused(p); }
int main(void) {
    int here = 5;
    printf("%d\n", one(&here, 0, 3, 4));
    printf("%d\n", plain(&here));
    printf("%d\n", again(&here, 0, 1, 2) + other(&here));
    return 0;
}
