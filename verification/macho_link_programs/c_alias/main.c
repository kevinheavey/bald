#include <stdio.h>
int real(int), other(int), count(void), tally(void);
extern int numbers[], figures[];
/* Clang takes two names for two addresses unless it cannot see them. */
static int (*volatile pointer)(int) = other;
static int *volatile table = figures;
int same(int x) { return x + 1; }
int also(int);
/* The linker calls this `main`. */
int start(void) {
    figures[1] = 11;
    count();
    printf("%d %d %d\n", other(2), numbers[1], tally());
    printf("%d %d %d\n", pointer == real, table == numbers, also(4));
    return 3;
}
