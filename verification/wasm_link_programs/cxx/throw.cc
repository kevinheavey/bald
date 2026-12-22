// Exceptions through WebAssembly's exception handling instructions.
#include <cstdio>
#include "throw.h"

struct Trace {
  const char *name;
  ~Trace() { printf("drop %s\n", name); }
};
static int depth(int n) {
  Trace trace{n ? "inner" : "innermost"};
  if (!n) throw Derived(7);
  return depth(n - 1);
}
template <class F> static void attempt(const char *what, F f) {
  try {
    f();
    printf("%s: nothing\n", what);
  } catch (int n) {
    printf("%s: int %d\n", what, n);
  } catch (const Base &b) {
    printf("%s: base %d\n", what, b.value());
  } catch (...) {
    printf("%s: something\n", what);
  }
}
int main() {
  attempt("quiet", [] {});
  attempt("int", [] { throw 5; });
  attempt("derived", [] { depth(1); });
  attempt("other file", [] { throw_from_other_file(12); });
  attempt("rethrown", [] {
    try {
      throw_from_other_file(20);
    } catch (Base &b) {
      printf("caught %d\n", b.value());
      throw;
    }
  });
  attempt("double", [] { throw 1.5; });
  printf("caught there: %d\n", catch_in_other_file([] { throw Derived(30); }));
}
