#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <malloc.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

int mallopt(int option, int value) {
    int (*next)(int, int) = dlsym(RTLD_NEXT, "mallopt");
    const char *name = option == M_MMAP_THRESHOLD ? "mmap" :
                       option == M_TRIM_THRESHOLD ? "trim" :
                       option == M_ARENA_MAX ? "arena" : "other";
    char line[80];
    int length = snprintf(line, sizeof(line), "%s=%d\n", name, value);
    int fd = open(getenv("HEAP_POLICY_LOG"), O_WRONLY | O_CREAT | O_APPEND, 0600);
    if (fd < 0 || write(fd, line, length) != length) _exit(99);
    close(fd);
    return next(option, value);
}
