#pragma once
#include <stddef.h>
#ifdef __cplusplus
extern "C" {
#endif
void *malloc(size_t);
void free(void *);
int abs(int);
int atexit(void (*)(void));
void exit(int) __attribute__((noreturn));
#ifdef __cplusplus
}
#endif
