#include "library.h"
thread_local int library_local = 3;
Problem::~Problem() {}
void fail(int n) { if (n) throw Special(n); }
void through(void (*f)(int)) {
    struct Guard { ~Guard() { puts("library frame unwound"); } } g;
    f(4);
}
int library_view() { return shared_static() * 100 + shared_inline * 10 + library_local; }
