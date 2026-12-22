#include <stdio.h>
int first(void);
extern int registered;
int main(void) { printf("%d %d\n", first(), registered); return 0; }
