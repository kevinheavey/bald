/* What a program without the Windows headers or a C runtime needs. */
typedef unsigned long DWORD;
#define API __declspec(dllimport)
API void *__stdcall GetStdHandle(DWORD);
API int __stdcall WriteFile(void *, const void *, DWORD, DWORD *, void *);
API __declspec(noreturn) void __stdcall ExitProcess(unsigned);

static void say(const char *s) {
    DWORD n = 0;
    while (s[n]) n++;
    WriteFile(GetStdHandle((DWORD)-11), s, n, &n, 0);
}
static void number(const char *name, long long v) {
    char b[24], *p = b + sizeof b;
    int minus = v < 0;
    unsigned long long u = minus ? 0 - (unsigned long long)v : (unsigned long long)v;
    *--p = 0;
    *--p = '\n';
    do *--p = '0' + (char)(u % 10); while (u /= 10);
    if (minus) *--p = '-';
    say(name);
    say(" ");
    say(p);
}
