// Exceptions that cross between C++ and JavaScript by the tag `__cpp_exception`.
#include "../c/host.h"

extern "C" {
void FROM_HOST(throw_number)(int n);
void *__cxa_begin_catch(void *object) noexcept { return object; }
void __cxa_end_catch() {}
}
namespace std { [[noreturn]] void terminate() noexcept { __builtin_trap(); } }

struct Cleanup {
  int n;
  ~Cleanup() { report("cleanup", n); }
};

// Whatever passes through runs the destructor.
extern "C" EXPORT int pass(int n) {
  Cleanup cleanup{n};
  throw_number(n);
  return n;
}
extern "C" EXPORT int caught(int n) {
  try {
    pass(n);
    return 0;
  } catch (...) {
    return 1;
  }
}
extern "C" EXPORT void raise(int n) {
  __builtin_wasm_throw(0, reinterpret_cast<void *>(n));
}
