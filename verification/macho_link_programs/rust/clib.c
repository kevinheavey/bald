#include <stdio.h>
int rust_sum(int), rust_catch(void);
int main(void) { printf("%d %d %d\n", rust_sum(10), rust_sum(3), rust_catch()); return 0; }
