#include "host.h"
int real(int n);
int __real_real(int n);
int __wrap_real(int n) { return __real_real(n) * 1000 + n; }
EXPORT void _start(void) { report("wrapped", real(3)); }
