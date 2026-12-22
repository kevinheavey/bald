#include "bare.h"
/* Called without dllimport, so the linker supplies a thunk. */
DWORD __stdcall GetCurrentProcessId(void);
API DWORD __stdcall GetProcessId(void *);
API void *__stdcall GetCurrentProcess(void);

extern int shared, zeros[1000];
extern const char *const words[3];
int twice(int);
int thrice(int);
int same(int (*)(int));
int maybe(void);

/* The linker sorts these by what follows the dollar sign. */
#define ROW(end) __attribute__((section(".rows$" end), used)) static int
ROW("c") last = 3;
ROW("a") first = 1;
extern int middle;

static int (*const table[])(int) = {twice, thrice, twice};
static int *inside = &zeros[500];
__declspec(selectany) int picked = 11;

void start(void) {
    int sum = 0;
    for (int i = 0; i < 1000; i++) sum |= zeros[i];
    number("zeros", sum);
    *inside = 6;
    number("inside", zeros[500]);
    for (int i = 0; i < 3; i++) number(words[i], table[i](shared + i));
    number("one address", same(twice));
    number("picked", picked);
    number("maybe", maybe());
    number("order", (&first < &middle) + (&middle < &last));
    number("thunk", GetCurrentProcessId() == GetProcessId(GetCurrentProcess()));
    ExitProcess(7);
}
