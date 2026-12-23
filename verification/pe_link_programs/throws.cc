#include "throws.h"
#include <cstdlib>
#include <windows.h>
static void show(const std::exception &e) {
    std::printf("caught %s\n", e.what());
    try {
        std::rethrow_if_nested(e);
    } catch (const std::exception &inner) {
        std::printf("nested in it, ");
        show(inner);
    }
}
// Through frames of the C library, which have no DWARF rows on i386.
static int compare(const void *a, const void *b) {
    if (*static_cast<const int *>(a) == 3 || *static_cast<const int *>(b) == 3) throw 3;
    return *static_cast<const int *>(a) - *static_cast<const int *>(b);
}
struct Partial {
    Note first{"first member"};
    Partial() { throw 'p'; }
    ~Partial() { std::puts("wrong"); }
};
// `terminate` is what this is about.
#pragma GCC diagnostic ignored "-Wterminate"
static void quiet() noexcept { throw 4; }
int main() {
    try { translate(throwing<1>, 2); }
    catch (const std::exception &e) { show(e); }
    try { elsewhere(1); }
    catch (const Tagged<2> &e) { show(e); }
    int numbers[] = {5, 1, 3, 2};
    try {
#ifdef __i386__
        compare(numbers, numbers + 2);
#endif
        std::qsort(numbers, 4, sizeof *numbers, compare);
    }
    catch (int n) { std::printf("compared %d\n", n); }
    try { Partial p; }
    catch (char c) { std::printf("partial %c\n", c); }
    std::exception_ptr kept;
    try { throw 1.5; }
    catch (...) { kept = std::current_exception(); }
    try { std::rethrow_exception(kept); }
    catch (double d) { std::printf("kept %.1f\n", d); }
    std::printf("same %d\n", address() == reinterpret_cast<void *>(translate));
    std::set_terminate([] {
        std::puts("terminated");
        std::fflush(stdout);
        TerminateProcess(GetCurrentProcess(), 6);
    });
    quiet();
}
