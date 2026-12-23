#include <stdio.h>
#include <string.h>

int near(int x);
int shared(int x);

int far(int a, double b, const char *name, int (*callback)(int)) {
    printf("%s %d %d\n", name, (int)(b * 2), (int)strlen(name));
    return near(a) + shared(a) + callback(a);
}
