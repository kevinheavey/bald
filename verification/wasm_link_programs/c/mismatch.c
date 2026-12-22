// Calls that disagree with the definition's type link, and trap only if run.
#include "host.h"
int FROM_HOST(traps)(const char *);
void helper(void);
EXPORT void wrong(void) { helper(); }
EXPORT void run(void) {
  report("before", 1);
  report("traps", traps("wrong"));
}
