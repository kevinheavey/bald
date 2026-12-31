// Test-only image. Resolve the two implementations under separate handles.
// Each comparison uses the live, read-only input in the actual linker.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

static void observed(_Atomic int *seen, const char *name) {
    if (atomic_exchange_explicit(seen, 1, memory_order_relaxed))
        return;
    const char *path = getenv("BALD_AUDIT_EVENTS");
    if (!path) abort();
    char event[160];
    int length = snprintf(event, sizeof(event), "%s %ld\n", name, (long)getpid());
    if (length <= 0 || (size_t)length >= sizeof(event)) abort();
    int fd = open(path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0 || write(fd, event, length) != length || close(fd)) abort();
}

@DEFINITIONS@

__attribute__((constructor))
static void initialize(void) {
    int flags = RTLD_NOW | RTLD_LOCAL | RTLD_NODELETE;
    void *native = dlopen("$ORIGIN/../rust/libcalls.so", flags);
    void *producer = dlopen("$ORIGIN/../rattle/libcalls.so", flags);
    if (!native || !producer || native == producer) abort();
    @RESOLVE@
}
