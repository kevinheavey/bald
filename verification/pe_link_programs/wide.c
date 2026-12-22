#include <stdio.h>
#include <windows.h>
/* Built with -municode, and with -mwindows for a program without a console. */
#ifdef GUI
int WINAPI wWinMain(HINSTANCE self, HINSTANCE none, PWSTR line, int show) {
    printf("%d %d %ls\n", self == GetModuleHandleW(NULL), none == NULL, line);
#else
int wmain(int argc, wchar_t **argv) {
    printf("%d %d\n", argc, lstrcmpW(argv[1], L"\x3b1\x3b2"));
#endif
    IMAGE_DOS_HEADER *dos = (void *)GetModuleHandleW(NULL);
    IMAGE_NT_HEADERS *nt = (void *)((char *)dos + dos->e_lfanew);
    printf("subsystem %d\n", nt->OptionalHeader.Subsystem);
    return 0;
}
