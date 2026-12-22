#pragma once
#ifdef __cplusplus
extern "C" {
#endif
int printf(const char *, ...) __attribute__((format(printf, 1, 2)));
int puts(const char *);
#ifdef __cplusplus
}
#endif
