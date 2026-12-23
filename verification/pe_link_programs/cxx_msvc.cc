// C++ exceptions and __try as Microsoft's ABI has them. Handlers are functions
// of their own, with their own rows, and tables hold addresses relative to
// the image. The frame handlers are in the DLLs that Wine provides.
extern "C" {
#include "bare.h"
API void __stdcall RaiseException(DWORD, DWORD, DWORD, const unsigned long long *);
int _fltused = 0;
void *memcpy(void *d, const void *s, unsigned long long n) {
    for (unsigned long long i = 0; i < n; i++) static_cast<volatile char *>(d)[i] = static_cast<const char *>(s)[i];
    return d;
}
}
// Microsoft's library has these in the part that is linked statically.
extern "C" const void *const type_info_table[1] __asm__("??_7type_info@@6B@") = {};
extern "C" void __std_terminate() { ExitProcess(9); }
void operator delete(void *) noexcept {}

struct Note {
    int n;
    Note(int n) : n(n) {}
    ~Note() { number("leave", n); }
};
struct Base { int code; Base(int code) : code(code) {} virtual ~Base() {} virtual int kind() { return 1; } };
struct Derived : Base { Derived(int code) : Base(code) {} int kind() override { return 2; } };
// In a group, as are its handlers, records and tables.
template <class T> int nested(int depth) {
    Note note(depth);
    try {
        if (!depth) throw T(40);
        return nested<T>(depth - 1);
    } catch (int n) {
        number("inner", n);
        throw Derived(n + 2);
    }
}
__declspec(noinline) inline int unused(int n) {
    Note note(n);
    try { return nested<int>(n); } catch (...) { return 8; }
}
int (*volatile choice)(int) = nested<int>;
static DWORD code;
static int filter(DWORD raised) { code = raised & 0xff; number("filter", code); return code == 9; }
static __declspec(noinline) void raise(DWORD code) { RaiseException(code, 0, 0, 0); }
static __declspec(noinline) void structured() {
    __try {
        __try { raise(0xE0000009); }
        __finally { number("finally", _abnormal_termination()); }
    } __except (filter(_exception_code())) { number("except", code); }
}
extern "C" void start() {
    try { choice(1); }
    catch (Base &b) { number("caught", b.code); number("kind", b.kind()); }
    try { nested<Derived>(1); }
    catch (const Derived &d) { number("derived", d.code); }
    try { try { throw 5L; } catch (...) { throw; } }
    catch (long n) { number("again", n); }
    structured();
    ExitProcess(4);
}
