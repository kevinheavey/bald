#include <stdio.h>
static int ready;
__attribute__((constructor)) static void one(void) { ready = 1; puts("second constructor 1"); }
__attribute__((constructor)) static void two(void) { ready++; puts("second constructor 2"); }
void second_file(void) { printf("ready %d\n", ready); }
