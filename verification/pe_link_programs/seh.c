#include <stdio.h>
#include <windows.h>
/* Structured exceptions, which only Clang can compile for MinGW. It guards
 * calls and no other instructions, so each fault is in its own function. */
static int *volatile nothing;
static DWORD code;
__attribute__((noinline)) static void store(void) { *nothing = 1; }
__attribute__((noinline)) static void fault(int n) {
    volatile char frame[300];
    frame[n] = 1;
    __try {
        if (n) fault(n - 1);
        else store();
    } __finally {
        printf("unwind %d\n", n);
    }
}
static int filter(EXCEPTION_POINTERS *e, DWORD accept) {
    code = e->ExceptionRecord->ExceptionCode;
    printf("filter %lx\n", code);
    return code == accept ? EXCEPTION_EXECUTE_HANDLER : EXCEPTION_CONTINUE_SEARCH;
}
int main(void) {
    __try {
        fault(2);
    } __except (filter(GetExceptionInformation(), EXCEPTION_ACCESS_VIOLATION)) {
        printf("caught %lx\n", code);
    }
    __try {
        __try {
            RaiseException(0xE0000001, 0, 0, NULL);
        } __except (filter(GetExceptionInformation(), 1)) {
            puts("wrong");
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        printf("outer %lx\n", code);
    }
    ULONG64 base;
    RUNTIME_FUNCTION *row = RtlLookupFunctionEntry((ULONG64)(void *)fault, &base, NULL);
    printf("row %d %d\n", row && base + row->BeginAddress == (ULONG64)(void *)fault,
           base == (ULONG64)GetModuleHandleA(NULL));
    return 0;
}
