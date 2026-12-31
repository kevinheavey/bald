// Check pointer signatures. The opaque C object has no Rust size contract.
#define _GNU_SOURCE
#include <stdio.h>
#include <sys/stat.h>

#define SIGNATURE(function, type) \
    _Static_assert(_Generic(&function, type: 1, default: 0), #function " signature")
SIGNATURE(tmpfile, FILE *(*)(void));
SIGNATURE(setvbuf, int (*)(FILE *, char *, int, size_t));
SIGNATURE(fflush, int (*)(FILE *));
SIGNATURE(fputc, int (*)(int, FILE *));
SIGNATURE(fgetc, int (*)(FILE *));
SIGNATURE(fileno, int (*)(FILE *));
SIGNATURE(fstat, int (*)(int, struct stat *));
SIGNATURE(rewind, void (*)(FILE *));
SIGNATURE(fclose, int (*)(FILE *));
_Static_assert(_IOFBF == 0, "fully buffered");
_Static_assert(sizeof(((struct stat *)0)->st_size) == 8, "file size");
_Static_assert(__builtin_offsetof(struct stat, st_size) == 48, "file size offset");
