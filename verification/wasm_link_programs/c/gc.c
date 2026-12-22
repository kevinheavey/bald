// Unreachable code goes away with what only it needs.
#include "host.h"
void FROM_HOST(never_imported)(void);
int nowhere(void);
int unused(void) { never_imported(); return nowhere(); }
static int by_pointer(void) { return 8; }
int (*const table[])(void) = {by_pointer};
int (*const unused_table[])(void) = {unused};
// LLD keeps such data only when it has a global name.
__attribute__((used, section("kept_items"))) const int item1 = 5;
__attribute__((used, section("kept_items"))) const int item2 = 6;
extern const int __start_kept_items[], __stop_kept_items[];

EXPORT void run(void) {
  report("pointer", table[0]());
  int sum = 0;
  for (const int *p = __start_kept_items; p < __stop_kept_items; p++) sum = sum * 10 + *p;
  report("items", sum);
}
