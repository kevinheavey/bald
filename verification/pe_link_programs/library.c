#include "library.h"
#include <stdio.h>
#include <windows.h>
int counter = 10;
struct pair pairs[3] = {{1, 2}, {3, 4}, {5, 6}};
const char *const title = "library";
static int *const here = &counter;
int bump(int n) { return *here += n; }
int apply(int (*f)(int), int n) { return f(n) + 1; }
void *address_of_counter(void) { return here; }
BOOL WINAPI DllMain(HINSTANCE self, DWORD why, LPVOID reserved) {
    if (why == DLL_PROCESS_ATTACH) { printf("attach %d\n", counter); fflush(stdout); }
    return TRUE;
}
