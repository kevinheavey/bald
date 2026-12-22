// Weak definitions, undefined weak names, aliases and linker symbols.
#include "host.h"
typedef unsigned long word;
int __attribute__((weak)) missing(int);
extern int __attribute__((weak)) missing_data;
int __attribute__((weak)) replaced(void) { return 1; }
int __attribute__((weak)) replaced_data = 1;
int __attribute__((weak)) kept(void) { return 5; }
static int target(int n) { return n + 100; }
int other_name(int) __attribute__((alias("target")));
extern char __heap_base, __data_end, __global_base, __dso_handle;
static int in_data = 1;
int call_kept(void);

EXPORT void run(void) {
  report("missing", missing == 0);
  report("missing data", &missing_data == 0);
  report("replaced", replaced() + replaced_data);
  report("kept", kept() + call_kept());
  report("alias", other_name(1) + target(2));
  report("alias address", other_name == target);
  report("data", (word)&in_data >= (word)&__global_base && (word)&in_data < (word)&__data_end);
  report("heap", (word)&__heap_base >= (word)&__data_end);
  report("handle", (word)&__dso_handle != 0);
  report("missing call", missing ? missing(1) : -1);
}
