#include <stdio.h>
/* All but `twice` are defined in a library that this program does not name. */
int add(int, int), choice(void), bump(void), twice(int);
extern int values[];
extern _Thread_local int counter;
static int *last = &values[2];
int main(void) {
    counter += 10;
    printf("%d %d %d\n", add(1, 2), twice(3), *last);
    printf("%d %d %d\n", choice(), bump(), counter);
    return 0;
}
