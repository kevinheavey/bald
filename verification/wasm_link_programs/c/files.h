#include "host.h"
typedef long word;
struct shape {
  const char *name;
  int (*area)(int, int);
  const short *side;
  struct shape *next;
};
extern struct shape shapes[3];
extern const short sides[8];
extern int counter;
extern char zeros[5000];
extern _Alignas(64) char aligned[3];
extern int *const inside;
extern const char *const suffix;
int bump(int by);
int square(int a, int b);
int triangle(int a, int b);
long long wide(long long a, float b, double c, int d);
int choose(int n);
int depth(int n);
int private_a(void);
int private_b(void);
