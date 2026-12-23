// Exceptions as Emscripten's `-fexceptions` does them: JavaScript throws, and
// calls that may throw go through imports named after their types.
#include "../c/host.h"

extern "C" {
int __THREW__, __threwValue;
EXPORT void setThrew(int threw, int value) {
  if (!__THREW__) __THREW__ = threw, __threwValue = value;
}
static long long storage[8];
void *__cxa_allocate_exception(unsigned long size) { return size > sizeof storage ? nullptr : storage; }
void __cxa_free_exception(void *) {}
void *__cxa_begin_catch(void *object) { return object; }
void __cxa_end_catch() {}
// What the class of a class without bases points to. Only addresses matter here.
void *_ZTVN10__cxxabiv117__class_type_infoE[3];
void *_ZTVN10__cxxabiv120__si_class_type_infoE[3];
}

namespace std { [[noreturn]] void terminate() noexcept { __builtin_trap(); } }

struct Fault {
  int code;
};
struct Other {
  int code;
};
struct Cleanup {
  const char *name;
  ~Cleanup() { report(name, 1); }
};
__attribute__((noinline)) static int risky(int n) {
  Cleanup cleanup{"cleanup"};
  if (n == 1) throw Fault{10};
  if (n == 2) throw Other{20};
  return n;
}
__attribute__((noinline)) static double wide(int n, double x) {
  if (n) throw Fault{30};
  return x * 2;
}
extern "C" EXPORT void run() {
  int (*volatile indirect)(int) = risky;
  for (int n = 0; n < 3; n++) {
    try {
      report("returned", indirect(n));
    } catch (const Fault &fault) {
      report("fault", fault.code);
    } catch (...) {
      report("something else", 0);
    }
  }
  try {
    report_float("wide", wide(0, 1.25));
    wide(1, 0);
  } catch (const Fault &fault) {
    report("wide fault", fault.code);
  }
}
