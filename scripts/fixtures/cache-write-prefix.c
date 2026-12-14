/* Linux/x86-64 test interposer for the relink_crash_prefixes suite. The tested
 * small, single-writer transactions update the selected cache with pwrite64. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static struct stat cache;
static long long step;
static size_t prefix;
static long long cut;
static const char *fault;
static int observe, mapped;

__attribute__((constructor))
static void select_cache(void) {
    const char *mode = getenv("CRASH_TEST_OBSERVE");
    observe = mode != NULL;
    mapped = observe && strcmp(mode, "mapped") == 0;
    if (mapped)
        return;
    if (stat(getenv("CRASH_TEST_CACHE"), &cache) != 0)
        _exit(2);
    fault = getenv("CRASH_TEST_FAULT");
    prefix = strtoull(getenv("CRASH_TEST_PREFIX"), NULL, 10);
    cut = atoll(getenv("CRASH_TEST_WRITE")); /* -1 traces an uninterrupted commit */
}

static int is_cache(int fd) {
    struct stat st;
    return !mapped && fd >= 0 && fstat(fd, &st) == 0 && st.st_dev == cache.st_dev && st.st_ino == cache.st_ino;
}

/* A writable shared mapping would bypass the write counter. Fail the
 * control run if a future linker starts using one for these fixtures. */
void *mmap64(void *addr, size_t len, int prot, int flags, int fd, off64_t offset) {
    if ((prot & PROT_WRITE) && (flags & MAP_SHARED) && is_cache(fd)) {
        dprintf(STDERR_FILENO, "crash test encountered a writable cache mapping\n");
        _exit(2);
    }
    return (void *)syscall(SYS_mmap, addr, len, prot, flags, fd, offset);
}

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t offset) {
    return mmap64(addr, len, prot, flags, fd, offset);
}

/* The test passes a socket as stdin. Keep the writer at this boundary
 * until the independent reader has checked the visible image. */
static void observe_store(void) {
    char reply;
    if (syscall(SYS_write, STDIN_FILENO, "?", 1) != 1 || read(STDIN_FILENO, &reply, 1) != 1 || reply != '!')
        _exit(2);
}

/* In mapped mode use the writer's existing before_store trace. The Rust
 * harness checks that every recorded store reached the reader. */
ssize_t write(int fd, const void *buf, size_t len) {
    static const char marker[] = "mapped-store ";
    if (mapped && fd == STDERR_FILENO && len >= sizeof(marker) - 1 && memcmp(buf, marker, sizeof(marker) - 1) == 0)
        observe_store();
    return syscall(SYS_write, fd, buf, len);
}

ssize_t pwrite64(int fd, const void *buf, size_t len, off64_t offset) {
    if (!is_cache(fd))
        return syscall(SYS_pwrite64, fd, buf, len, offset);

    dprintf(STDERR_FILENO, "cache-write %lld %zu\n", (long long)offset, len);
    if (observe)
        observe_store();
    if (step++ == cut) {
        if (fault && strcmp(fault, "enospc") == 0) {
            /* Exercise the kernel's ENOSPC without filling a shared volume. */
            int full = open("/dev/full", O_WRONLY | O_CLOEXEC);
            ssize_t n = syscall(SYS_pwrite64, full, buf, len, offset);
            int error = errno;
            if (n != -1 || error != ENOSPC || close(full) != 0)
                _exit(2);
            dprintf(STDERR_FILENO, "cache-fault enospc\n");
            errno = error;
            return n;
        }
        if (prefix > len)
            _exit(2);
        if (prefix && syscall(SYS_pwrite64, fd, buf, prefix, offset) != (ssize_t)prefix)
            _exit(2);
        if (fault && strcmp(fault, "short") == 0) {
            if (!prefix || prefix >= len)
                _exit(2);
            dprintf(STDERR_FILENO, "cache-fault short\n");
            return (ssize_t)prefix;
        }
        _exit(86); /* No destructors, rollback, teardown or later writes. */
    }
    ssize_t n = syscall(SYS_pwrite64, fd, buf, len, offset);
    if (n != (ssize_t)len)
        _exit(2);
    return n;
}
