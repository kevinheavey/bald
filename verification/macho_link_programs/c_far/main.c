/* The program has more code than an arm64 call can cross. */
#include <stdio.h>

int far(int a, double b, const char *name, int (*callback)(int));
int middle(int x);

int near(int x) { return 2 * x; }

__attribute__((weak)) int shared(int x) { return x + 100; }

static int local(int x) { return x - 1; }

int main(void) {
    printf("main %d\n", far(3, 2.5, "far", local));
    printf("middle %d\n", middle(5));
    return far(1, 0.5, "again", near);
}
