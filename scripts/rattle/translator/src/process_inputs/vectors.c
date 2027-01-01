// The dynamic loader passes the original Linux process vectors to
// constructors in a glibc executable. Keep their original order and
// byte strings. The application must not mutate the startup vectors.
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

#if !defined(__x86_64__) || !defined(__linux__) || !defined(__GLIBC__) || defined(__ILP32__)
#error "GNU/Linux x86-64 startup ABI required"
#endif

static char **rt_argv;
static char **rt_envp;
static size_t rt_argc, rt_envc, rt_pairs;

__attribute__((constructor(101)))
static void rt_capture_vectors(int argc, char **argv, char **envp) {
    if (rt_argv || argc < 0 || !argv || !envp || argv[argc] != NULL) abort();
    rt_argv = argv;
    rt_envp = envp;
    rt_argc = (size_t)argc;
    while (envp[rt_envc]) {
        const char *s = envp[rt_envc++];
        if (s[0] && strchr(s + 1, '=')) ++rt_pairs;
    }
}

size_t rt_input_count(int32_t kind) {
    if (!rt_argv) abort();
    switch (kind) {
        case 0: return rt_argc;
        case 1: return rt_envc;
        case 2: return rt_pairs;
        default: abort();
    }
}

const uint8_t *rt_input_entry(int32_t kind, size_t index, size_t *length) {
    if ((kind != 0 && kind != 1) || index >= rt_input_count(kind)) abort();
    const char *str = (kind ? rt_envp : rt_argv)[index];
    if (!str || !length) abort();
    *length = strlen(str);
    return (const uint8_t *)str;
}
