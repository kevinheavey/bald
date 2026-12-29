// GCC tests the address of a weak function and then calls it directly. If nothing
// defines it, the call never runs, and address zero is out of its reach.
#include <stdio.h>

int missing(int) __attribute__((weak));
int present(int) __attribute__((weak));

__attribute__((noinline)) int called(int n) {
  int sum = n;
  if (missing) sum += missing(1);
  if (present) sum += present(2);
  return sum;
}

__attribute__((noinline)) int jumped(int n) {
  if (missing) return missing(n);
  return n + 5;
}

int main(void) {
  printf("called %d\n", called(4));
  printf("jumped %d\n", jumped(4));
  printf("defined %d %d\n", missing != 0, present != 0);
}
