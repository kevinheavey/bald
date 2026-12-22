#include <dlfcn.h>
#include <stdio.h>
int host_value = 20;
int host_add(int x) { return x + host_value; }
int main(void) {
    void *h = dlopen("./plugin.bundle", RTLD_NOW);
    if (!h) { puts(dlerror()); return 1; }
    int (*f)(int) = (int (*)(int))dlsym(h, "plugin");
    host_value = 30;
    printf("%d %d %d\n", f(1), dlsym(h, "secret") == 0, dlsym(RTLD_DEFAULT, "host_add") == (void *)host_add);
    return dlclose(h);
}
