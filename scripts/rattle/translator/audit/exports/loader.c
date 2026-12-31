// Check the outputs through the system dynamic loader. Every exported
// function reads a private datum set only by the DSO initializer.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    int total = atoi(argv[1]);
    void *handle = dlopen("./app", RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        fprintf(stderr, "%s\n", dlerror());
        return 3;
    }
    if (total <= 0 || dlsym(handle, "entry_absent")) return 4;
    for (int i = 0; i < total; ++i) {
        char name[64];
        snprintf(name, sizeof(name), "entry_%06d", i);
        int (*f)(void) = dlvsym(handle, name, "EXPORTS_1");
        if (!f || (void *)f != dlsym(handle, name) || f() != i + 239) {
            fprintf(stderr, "bad loader result for %s\n", name);
            return 5;
        }
    }
    return dlclose(handle) != 0;
}
