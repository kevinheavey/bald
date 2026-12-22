#include "throw.h"
void throw_from_other_file(int n) { throw Derived(n); }
int catch_in_other_file(void (*f)()) {
  try {
    f();
  } catch (const Derived &d) {
    return d.value();
  }
  return 0;
}
