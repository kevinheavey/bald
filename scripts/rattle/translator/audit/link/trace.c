// Diagnostic image only. The measured linker binds directly to the producer.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

typedef struct { uintptr_t storage[3]; } Raw;
typedef struct { const uint64_t *data; size_t length; } View;
_Static_assert(sizeof(Raw) == 24 && _Alignof(Raw) == 8, "wrong aggregate ABI");
_Static_assert(sizeof(View) == 16 && _Alignof(View) == 8, "wrong slice ABI");

static Raw (*encode)(uint64_t *, size_t, uint64_t);
static View (*view)(const Raw *);
static void (*release)(Raw);

__attribute__((constructor))
static void initialize(void) {
    void *lib = dlopen(PRODUCER, RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE);
    if (!lib) abort();
    encode = dlsym(lib, "bald_relr_encode");
    view = dlsym(lib, "bald_relr_view");
    release = dlsym(lib, "bald_relr_release");
    if (!encode || !view || !release) abort();
}

static void record(const char *kind, View result, size_t input, uint64_t width) {
    int saved = errno;
    if (result.length && (!result.data || (uintptr_t)result.data % 8)) abort();
    const char *path = getenv("BALD_AUDIT_EVENTS");
    if (!path) abort();
    char event[160];
    int size = snprintf(event, sizeof(event), "%s %ld %" PRIxPTR " %zu %zu %" PRIu64 "\n",
                        kind, (long)getpid(), (uintptr_t)result.data, result.length, input, width);
    if (size < 0 || (unsigned)size >= sizeof(event)) abort();
    int fd = open(path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0 || write(fd, event, size) != size || close(fd)) abort();
    errno = saved;
}

Raw bald_relr_encode(uint64_t *sites, size_t len, uint64_t width) {
    if (width != 4 && width != 8) abort();
    Raw output = encode(sites, len, width);
    for (size_t i = 1; i < len; ++i)
        if (sites[i] < sites[i-1]) abort();
    record("encode", view(&output), len, width);
    return output;
}

View bald_relr_view(const Raw *words) {
    View result = view(words);
    record("view", result, 0, 0);
    return result;
}

void bald_relr_release(Raw words) {
    View result = view(&words);
    record("release", result, 0, 0);
    release(words);
}
