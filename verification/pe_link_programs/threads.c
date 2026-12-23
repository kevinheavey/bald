#include <stdio.h>
#include <windows.h>
/* Compiled by Clang, which uses the native thread-local directory. */
static _Thread_local int start = 7, zero;
/* Wine 9 aligns the block to no more than two pointers. */
#define ALIGNMENT (2 * sizeof(void *))
static _Thread_local _Alignas(ALIGNMENT) char wide[64];
extern _Thread_local int other;
/* A COMDAT section, read before those of the C runtime that enclose the table. */
__declspec(selectany) _Thread_local int shared = 33;
static LONG calls;
static void NTAPI callback(PVOID self, DWORD why, PVOID reserved) {
    if (why == DLL_THREAD_ATTACH) InterlockedIncrement(&calls);
}
__attribute__((section(".CRT$XLC"), used)) static PIMAGE_TLS_CALLBACK hook = callback;
static DWORD WINAPI work(void *p) {
    start += *(int *)p;
    zero++;
    other *= 2;
    *(int *)p = start * 1000 + zero * 100 + other;
    return (ULONG_PTR)wide % ALIGNMENT == 0 && shared++ == 33;
}
int main(void) {
    int data[3] = {1, 2, 3};
    HANDLE t[3];
    start = 50;
    LONG before = calls;
    for (int i = 0; i < 3; i++) t[i] = CreateThread(NULL, 0, work, &data[i], 0, NULL);
    WaitForMultipleObjects(3, t, TRUE, INFINITE);
    for (int i = 0; i < 3; i++) {
        DWORD ok;
        GetExitCodeThread(t[i], &ok);
        printf("%d %lu\n", data[i], ok);
    }
    printf("%d %d %d\n", start, zero, other);
    printf("shared %d\n", shared);
    printf("%d\n", calls - before >= 3);
    return 0;
}
