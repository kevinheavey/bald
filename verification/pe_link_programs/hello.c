#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>
#include <windows.h>

static int ascending(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
__attribute__((constructor)) static void before(void) { puts("before"); }
__attribute__((destructor)) static void after(void) { puts("after"); fflush(stdout); }
static void leaving(void) { puts("leaving"); }
int unused(void) { return puts("never called"); }
static char big[1 << 20];

int main(int argc, char **argv) {
    int v[] = {5, -3, 9, 0, 2};
    atexit(leaving);
    printf("%d arguments, last %s\n", argc, argv[argc - 1]);
    qsort(v, 5, sizeof *v, ascending);
    for (int i = 0; i < 5; i++) printf("%d%c", v[i], i < 4 ? ' ' : '\n');
    printf("%.6f %.3e %s %lld\n", sqrt(2.0), pow(10.0, 20.0), "text", 1234567890123LL);
    char *p = malloc(100000);
    memset(p, 'x', 99999);
    p[99999] = 0;
    printf("%u %d\n", (unsigned)strlen(p), big[sizeof big - 1]);
    free(p);
    printf("%s\n", getenv("PE_LINK_WORD"));
    errno = 0;
    FILE *f = fopen("no such file", "r");
    printf("%d %d\n", f == NULL, errno == ENOENT);
    char path[MAX_PATH];
    GetModuleFileNameA(NULL, path, sizeof path);
    printf("%s\n", strrchr(path, '\\') + 1);
    return 42;
}
