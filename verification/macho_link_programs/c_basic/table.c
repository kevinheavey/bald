#include "table.h"
static const int weights[] = {3, 5, 7};
int calls;
static int twice(int x) { calls++; return x * 2; }
static int square(int x) { calls++; return x * x; }
int negate(int x) { calls++; return -x; }
/* Pointers to code, strings and the middle of an array. */
const struct entry entries[] = {{"twice", twice, &weights[0]}, {"square", square, &weights[1]}, {"negate", negate, weights + 2}};
const int entry_count = sizeof entries / sizeof *entries;
int sum(const int *p, int n) { int s = 0; for (int i = 0; i < n; i++) s += p[i]; return s; }
