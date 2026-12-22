#include "library.h"
#include <stdio.h>
#include <windows.h>
/* A field inside imported data. Without dllimport the runtime must fix up
 * this pointer and the direct references below. */
#ifdef PLAIN
static int *const field = &pairs[2].b;
#else
#define field (&pairs[2].b)
#endif
static int local(int n) { return n * 10; }
int main(void) {
#ifdef DELAYED
    printf("loaded %d\n", GetModuleHandleA("library.dll") != NULL);
    fflush(stdout);
#endif
    printf("%d\n", bump(5));
#ifdef DELAYED
    printf("loaded %d\n", GetModuleHandleA("library.dll") != NULL);
#else
    counter += 100;
    printf("%d %d\n", bump(1), &counter == address_of_counter());
    printf("%s %d %d\n", title, pairs[1].a, *field);
#endif
    printf("%d\n", apply(local, 4));
    printf("%d\n", GetProcAddress(GetModuleHandleA("library.dll"), "bump") != NULL);
    return 0;
}
