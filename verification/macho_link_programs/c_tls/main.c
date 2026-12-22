#include <stdio.h>
extern _Thread_local int counter;
extern _Thread_local char buffer[100];
static _Thread_local long local = 1234567890123;
static _Thread_local _Alignas(32) int aligned = 8;
int bump(void);
int main(void) {
    counter += 10;
    printf("%d %d\n", bump(), counter);
    buffer[99] = 'x';
    printf("%d %ld %d %d\n", buffer[0] + buffer[99], local, aligned, (int)((unsigned long)&aligned % 32));
    return 0;
}
