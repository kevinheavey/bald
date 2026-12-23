#include "bare.h"
int shared = 40, zeros[1000];
__declspec(selectany) int picked = 11;
const char *const words[3] = {"zero", "one", "two"};
__attribute__((section(".rows$b"), used)) int middle = 2;
int twice(int n) { return 2 * n; }
int thrice(int n) { return 3 * n; }
int same(int (*f)(int)) { return f == twice; }

int fallback(void) { return 5; }
#ifdef _MSC_VER
#ifdef _M_IX86
#pragma comment(linker, "/alternatename:_absent=_fallback")
#else
#pragma comment(linker, "/alternatename:absent=fallback")
#endif
int absent(void);
#else
__attribute__((weak)) int absent(void) { return 5; }
#endif
int maybe(void) { return absent(); }
