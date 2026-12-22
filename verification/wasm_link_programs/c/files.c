// References of every ordinary kind between two files: calls, data, offsets
// into data, tables of functions, and pointers stored in data.
#include "files.h"

static int hidden = 3;
int private_a(void) { return hidden += 10; }

static int apply(int (*f)(int, int), int a, int b) { return f(a, b); }

EXPORT void run(void) {
  int total = 0;
  for (struct shape *s = shapes; s; s = s->next) {
    int area = s->area(s->side[0], s->side[1]);
    report(s->name, area);
    total += area;
  }
  report("total", total);
  report("side", sides[7]);
  report("counter", counter);
  report("bumped", bump(5) + bump(6));
  report("counter again", counter);
  report("inside", *inside);
  report("suffix", suffix[0]);
  report("private", private_a() * 100 + private_b());
  report("same function", shapes[0].area == square);
  report("other function", shapes[1].area == square);
  report("apply", apply(square, 9, 9) + apply(triangle, 4, 6));
  report("wide", wide(1LL << 40, 0.5f, 0.25, -7));
  int sum = 0;
  for (int i = 0; i < 5000; i++) sum += zeros[i];
  report("zeros", sum);
  zeros[4999] = 9;
  report("zeros end", zeros[4999] + aligned[0]);
  report("alignment", (word)aligned % 64);
  int choices = 0;
  for (int i = -1; i < 9; i++) choices = choices * 3 + choose(i);
  report("choices", choices);
  report("depth", depth(100));
}
