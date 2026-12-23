#include <stdio.h>
int plus(int, int), sum(int, int), mine(int), own(int), first(void);
extern int data[];
/* Clang takes two names for two addresses unless it cannot see them. */
static int (*volatile total)(int, int) = sum;
static int (*volatile renamed)(int) = mine;
int main(void) {
    data[0] = 40;
    printf("%d %d %d\n", plus(1, 2), sum(3, 4), plus == total);
    printf("%d %d %d\n", mine(5), own == renamed, first() + data[2]);
    return 0;
}
