// A library: the host calls its exports after `_initialize`.
#include <stdio.h>
#include <stdlib.h>
static int *numbers;
__attribute__((constructor)) static void start(void) {
  numbers = malloc(4 * sizeof *numbers);
  for (int i = 0; i < 4; i++) numbers[i] = i * i;
}
__attribute__((export_name("sum"))) int sum(void) { return numbers[1] + numbers[2] + numbers[3]; }
__attribute__((export_name("say"))) int say(void) { return printf("hello\n"); }
