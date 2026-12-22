#include "bare.h"
__declspec(dllexport) int level = 3;
static int *where = &level;
__declspec(dllexport) int raise_level(int by) { return *where += by; }
int __stdcall attach(void *self, DWORD why, void *reserved) {
    if (why == 1) say("attach\n");
    return 1;
}
