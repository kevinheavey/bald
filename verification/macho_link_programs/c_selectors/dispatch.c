#include <stdio.h>
#include <string.h>
/* Stands in for the runtime. */
int objc_msgSend(int *self, const char *selector, int a, int b) {
    printf("[%d %s]\n", *self, selector);
    return strcmp(selector, "one:two:") ? *self : a * b;
}
