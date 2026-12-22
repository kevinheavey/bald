#include "files.h"

static int hidden = 5;
int private_b(void) { return hidden += 20; }

const short sides[8] = {2, 3, 4, 5, 6, 7, 8, -9};
int counter = 40;
char zeros[5000];
_Alignas(64) char aligned[3] = {1, 2, 3};
static int numbers[4] = {10, 20, 30, 40};
int *const inside = &numbers[2];
const char *const suffix = &"a string with a suffix"[16];

int bump(int by) { return counter += by; }
int square(int a, int b) { return a * b; }
int triangle(int a, int b) { return a * b / 2; }
struct shape shapes[3] = {
    {"square", square, sides, &shapes[1]},
    {"triangle", triangle, sides + 2, &shapes[2]},
    {"last", triangle, &sides[5], 0},
};
long long wide(long long a, float b, double c, int d) { return a + (long long)(b * 8 + c * 4) + d; }

// Clang makes this a branch table.
__attribute__((noinline)) int choose(int n) {
  extern int choose_other(int);
  switch (n) {
  case 0: return bump(0) & 1;
  case 1: return 2;
  case 2: return choose_other(n);
  case 3: return 1;
  case 4: return 0;
  case 5: return choose_other(1);
  case 6: return 2;
  default: return 1;
  }
}
int choose_other(int n) { return n & 1; }

// Uses the shadow stack.
int depth(int n) {
  volatile char here[256];
  here[n] = n;
  return n ? depth(n - 1) + here[n] : 0;
}
