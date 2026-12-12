#include <dlfcn.h>
#include <stdint.h>
int main(int argc, char **argv) {
  void *h = argc == 2 ? dlopen(argv[1], RTLD_NOW | RTLD_LOCAL) : 0;
  if (!h) return 127;
  int (*api)(void) = (int (*)(void))(uintptr_t)dlsym(h, "api");
  return api ? api() : 126;
}
