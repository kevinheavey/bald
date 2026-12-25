"""What a writable view of a finished file does to those who open it, what unmapping it costs, and when its time changes."""
import subprocess
import sys
from pathlib import Path

SOURCE = r"""
#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static double now(void) { LARGE_INTEGER c, f; QueryPerformanceCounter(&c); QueryPerformanceFrequency(&f); return 1e3 * c.QuadPart / f.QuadPart; }
static void *views[64]; static size_t part;
static DWORD WINAPI fill(void *i) { memset(views[(size_t)i], 0x5a, part); return 0; }
static DWORD WINAPI unmap(void *i) { UnmapViewOfFile(views[(size_t)i]); return 0; }
static void all(int n, LPTHREAD_START_ROUTINE work) {
    HANDLE t[64]; for (int i = 0; i < n; i++) t[i] = CreateThread(0, 0, work, (void *)(size_t)i, 0, 0);
    WaitForMultipleObjects(n, t, TRUE, INFINITE); for (int i = 0; i < n; i++) CloseHandle(t[i]);
}
static const char *opens(DWORD share) {
    static char text[32]; HANDLE h = CreateFileA("v.bin", GENERIC_READ, share, 0, OPEN_EXISTING, 0, 0);
    if (h == INVALID_HANDLE_VALUE) { sprintf(text, "error %lu", GetLastError()); return text; }
    CloseHandle(h); return "opens";
}
static long long first;
static void when(const char *what) {
    HANDLE h = CreateFileA("v.bin", FILE_READ_ATTRIBUTES, 7, 0, OPEN_EXISTING, 0, 0); FILETIME w; GetFileTime(h, 0, 0, &w); CloseHandle(h);
    long long t = ((long long)w.dwHighDateTime << 32) | w.dwLowDateTime; if (!first) first = t;
    printf("    %s: time %+.1f ms, nobody else writes: %s\n", what, (t - first) / 1e4, opens(FILE_SHARE_READ));
}
int main(int argc, char **argv) {
    size_t size = (size_t)atoi(argv[1]) << 20; int n = atoi(argv[2]); int reader = strstr(argv[3], "reader") != 0, set = strstr(argv[3], "settime") != 0;
    part = size / n; DeleteFileA("v.bin");
    HANDLE f = CreateFileA("v.bin", GENERIC_READ | GENERIC_WRITE, 7, 0, CREATE_ALWAYS, 0, 0);
    LARGE_INTEGER end; end.QuadPart = size; SetFilePointerEx(f, end, 0, FILE_BEGIN); SetEndOfFile(f);
    HANDLE s = CreateFileMappingA(f, 0, PAGE_READWRITE, 0, 0, 0);
    for (int i = 0; i < n; i++) views[i] = MapViewOfFile(s, FILE_MAP_WRITE, (DWORD)((i * part) >> 32), (DWORD)(i * part), part);
    CloseHandle(s);
    all(n, fill);
    if (set) { FILETIME t; GetSystemTimePreciseAsFileTime(&t); SetFileTime(f, 0, 0, &t); }
    void *read = 0;
    if (reader) { s = CreateFileMappingA(f, 0, PAGE_READONLY, 0, 0, 0); read = MapViewOfFile(s, FILE_MAP_READ, 0, 0, 0); CloseHandle(s); }
    CloseHandle(f); when("written, handle closed");
    Sleep(200); when("200 ms later");
    double t = now(); all(n, unmap); t = now() - t;
    printf("    unmapped in %.2f ms\n", t); when("unmapped");
    if (read) { t = now(); BOOL ok = FlushViewOfFile(read, 0); printf("    flushed by the reader: %d in %.1f ms\n", ok, now() - t); when("flushed"); }
    for (int i = 0; i < 4; i++) { Sleep(1500); if (i % 2) when("later"); }
    if (read) UnmapViewOfFile(read);
    when("end"); return 0;
}
"""


def main():
    Path("v.c").write_text(SOURCE)
    subprocess.run(["cl", "/nologo", "/O2", "v.c"], check=True)
    for size, views, mode in ((8, 1, "plain"), (8, 1, "reader"), (8, 1, "settime"), (8, 1, "reader settime"), (64, 1, "reader settime"),
                              (64, 4, "reader settime"), (512, 1, "reader settime"), (512, 4, "reader settime"), (512, 32, "reader settime")):
        print(f"{size} MiB in {views} views, {mode}:", flush=True)
        print(subprocess.run(["v.exe", str(size), str(views), mode], capture_output=True, text=True, check=True).stdout, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
