/* Built twice with one preferred address, so that the loader must move one. */
#include <windows.h>
static int state = ID;
static int *cells[3] = {&state, 0, &state};
static int get(void) { return *cells[2]; }
int (*const entry)(void) = get;
__declspec(dllexport) int run(int add) { *cells[0] += add; return entry(); }
