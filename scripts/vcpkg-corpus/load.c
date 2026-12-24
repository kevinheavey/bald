/* Loads each DLL and asks Windows for each of its exports by name. */
#include <windows.h>
#include <stdio.h>

static int load(const char *path) {
    HMODULE m = LoadLibraryExA(path, NULL, LOAD_WITH_ALTERED_SEARCH_PATH);
    if (!m) {
        printf("%s: error %lu\n", path, GetLastError());
        return 1;
    }
    BYTE *base = (BYTE *)m;
    IMAGE_NT_HEADERS *nt = (IMAGE_NT_HEADERS *)(base + ((IMAGE_DOS_HEADER *)base)->e_lfanew);
    IMAGE_DATA_DIRECTORY d = nt->OptionalHeader.DataDirectory[IMAGE_DIRECTORY_ENTRY_EXPORT];
    DWORD bad = 0, n = 0;
    if (d.Size) {
        IMAGE_EXPORT_DIRECTORY *e = (IMAGE_EXPORT_DIRECTORY *)(base + d.VirtualAddress);
        DWORD *names = (DWORD *)(base + e->AddressOfNames);
        for (n = 0; n < e->NumberOfNames; n++)
            if (!GetProcAddress(m, (char *)base + names[n])) {
                if (!bad++) printf("%s: no %s\n", path, (char *)base + names[n]);
            }
    }
    printf("%s: %lu names, %lu missing\n", strrchr(path, '\\') ? strrchr(path, '\\') + 1 : path, n, bad);
    return bad != 0;
}

int main(int argc, char **argv) {
    SetErrorMode(SEM_FAILCRITICALERRORS | SEM_NOGPFAULTERRORBOX);
    setvbuf(stdout, NULL, _IONBF, 0);
    int bad = 0;
    for (int i = 1; i < argc; i++) bad |= load(argv[i]);
    return bad;
}
