#include <stdio.h>
extern int shared_value, shared_array[];
int inner(int), outer(int), own_address(int (*)(int));
/* Bound at load: data with an addend, and a function. */
static int *third = &shared_array[2];
static int (*const pointer)(int) = inner;
int main(void) {
    printf("%d %d\n", inner(1), outer(1));
    shared_value = 100;
    printf("%d %d %d\n", pointer(1), *third, own_address(pointer) && own_address(inner));
    return 0;
}
