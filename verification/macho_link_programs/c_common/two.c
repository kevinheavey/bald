#include <stdio.h>
int defined = 42;
char bigger[400];
char aligned[8] __attribute__((aligned(256)));
extern int only_here;
int main(void) {
    bigger[399] = 1;
    only_here = 5;
    printf("%d %d %d %d\n", defined, bigger[399] + aligned[7], only_here, (int)((unsigned long)aligned % 256));
    return 0;
}
