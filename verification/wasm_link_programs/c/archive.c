// Which archive members enter, and the order of constructors.
#include "host.h"
int first(void);
extern volatile int order;  // Volatile, or Clang runs constructors itself.
__attribute__((weak)) int fallback(void) { return 1; }
int only_strong(void);

__attribute__((constructor(200))) static void late(void) { order = order * 10 + 2; }
__attribute__((constructor(101))) static void early(void) { order = order * 10 + 1; }
__attribute__((constructor)) static void last(void) { order = order * 10 + 4; }

EXPORT void _start(void) {
  extern void __wasm_call_ctors(void);
  __wasm_call_ctors();
  report("order", order);
  report("first", first());
  report("fallback", fallback());
  report("only strong", only_strong());
}
