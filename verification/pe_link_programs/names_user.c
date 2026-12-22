#include <stdio.h>
#include <windows.h>
int external(void);
int WINAPI decorated(int, int);
int nameless(void);
__declspec(dllimport) int value;
int main(void) {
    HMODULE m = GetModuleHandleA("names.dll");
    printf("%d %d %d %d\n", external(), decorated(6, 7), nameless(), value);
    printf("%d\n", (void *)GetProcAddress(m, "external") == (void *)GetProcAddress(m, MAKEINTRESOURCEA(5)));
    printf("%d\n", ((int (*)(void))GetProcAddress(m, MAKEINTRESOURCEA(9)))());
    printf("%d\n", ((DWORD (WINAPI *)(void))GetProcAddress(m, "forwarded"))() == GetCurrentProcessId());
    printf("%d %d %d\n", GetProcAddress(m, "nameless") == NULL, GetProcAddress(m, "internal") == NULL,
           GetProcAddress(m, "hidden") == NULL);
    return 0;
}
