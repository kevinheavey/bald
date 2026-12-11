#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <string.h>
#include <unistd.h>
static void reject_libctf(const char *name) {
  if (name && strstr(name, "libctf")) {
    const char message[] = "native CTF attempted to dlopen libctf\n";
    write(2, message, sizeof(message) - 1); _exit(98);
  }
}
void *dlopen(const char *name, int flags) {
  static void *(*next)(const char *, int);
  reject_libctf(name);
  if (!next) next = dlsym(RTLD_NEXT, "dlopen");
  return next(name, flags);
}
void *dlmopen(Lmid_t namespace, const char *name, int flags) {
  static void *(*next)(Lmid_t, const char *, int);
  reject_libctf(name);
  if (!next) next = dlsym(RTLD_NEXT, "dlmopen");
  return next(namespace, name, flags);
}
