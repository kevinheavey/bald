#include <stdio.h>
int tentative[4], chosen(void), from_archive(void), deep(int);
#ifdef __clang__
int optional(void) __attribute__((weak));
#else
/* MinGW GCC leaves an ordinary undefined symbol, which no linker accepts. */
#define optional 0
#endif
extern int (*const exported)(void);
int main(void) {
    printf("%d %d\n", tentative[0], tentative[3]);
    printf("%d\n", chosen());
    printf("%s\n", optional ? "present" : "absent");
    printf("%d %d\n", from_archive(), exported == from_archive);
    printf("%d\n", deep(5));
    return 0;
}
