/* Linked only into the audit binaries. Log the deliberate failing calls at
 * the libc boundary before its retries and page rounding. Never allocate
 * from a wrapper. Leave ordinary allocation traffic alone. */
#include <stddef.h>
#include <stdint.h>
#include <unistd.h>

#define HUGE ((size_t)1 << 59)

static void record(uint64_t op, size_t a, size_t b) {
    uint64_t data[3] = {op, a, b};
    if (write(2, data, sizeof data) != (ssize_t)sizeof data) {
        _exit(97);
    }
}

void *__real_malloc(size_t);
void *__real_calloc(size_t, size_t);
void *__real_realloc(void *, size_t);
int __real_posix_memalign(void **, size_t, size_t);

void *__wrap_malloc(size_t size) {
    if (size >= HUGE) record(1, size, 0);
    return __real_malloc(size);
}

void *__wrap_calloc(size_t count, size_t size) {
    if (count >= HUGE || size >= HUGE) record(2, count, size);
    return __real_calloc(count, size);
}

void *__wrap_realloc(void *old, size_t size) {
    if (size >= HUGE) record(3, size, old != NULL);
    return __real_realloc(old, size);
}

int __wrap_posix_memalign(void **p, size_t align, size_t size) {
    if (size >= HUGE) record(4, align, size);
    return __real_posix_memalign(p, align, size);
}
