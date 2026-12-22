#include <stdio.h>
#include <stdlib.h>
void second_file(void);
__attribute__((constructor)) static void a(void) { puts("main constructor"); }
__attribute__((destructor)) static void b(void) { puts("main destructor"); }
static void late(void) { puts("atexit"); }
int main(void) { atexit(late); second_file(); exit(4); }
