#include <stdio.h>
#include <windows.h>
int main(void) {
    HMODULE one = LoadLibraryA("one.dll"), two = LoadLibraryA("two.dll");
    int (*f)(int) = (void *)GetProcAddress(one, "run"), (*g)(int) = (void *)GetProcAddress(two, "run");
    printf("%d %d\n", f(10), g(20));
    printf("%d %d\n", f(10), g(20));
    printf("%d\n", one != two);
    int freed = FreeLibrary(one);
    printf("%d %d\n", freed, GetModuleHandleA("one.dll") == NULL);
    return g(0);
}
