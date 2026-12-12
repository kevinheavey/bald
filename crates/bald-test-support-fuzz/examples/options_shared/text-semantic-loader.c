#include <dlfcn.h>
#include <stdint.h>
#include <stdio.h>
int main(int argc, char **argv) {
  static const char *names[] = {
    "api_alpha", "api_beta", "api_gamma",
    "helper_one", "helper_two", "private_hidden"
  };
  static const int values[] = {3, 5, 7, 11, 13, 17};
  void *h = argc == 2 ? dlopen(argv[1], RTLD_NOW | RTLD_LOCAL) : 0;
  if (!h) { fprintf(stderr, "%s\n", dlerror()); return 127; }
  int mask = 0;
  for (unsigned i = 0; i < sizeof(names) / sizeof(names[0]); ++i) {
    int (*fn)(void) = (int (*)(void))(uintptr_t)dlsym(h, names[i]);
    if (fn) {
      if (fn() != values[i]) return 100 + (int)i;
      mask |= 1 << i;
    }
  }
  return mask;
}
