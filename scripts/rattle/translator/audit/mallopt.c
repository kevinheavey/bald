// Linux/glibc observation for the private allocator client only.
#include <errno.h>
#include <malloc.h>
#include <stdint.h>
#include <unistd.h>

_Static_assert(M_MMAP_THRESHOLD == -3 && M_TRIM_THRESHOLD == -1 && M_ARENA_MAX == -8, "glibc options");
_Static_assert(__builtin_types_compatible_p(__typeof__(&mallopt), int (*)(int, int)), "mallopt signature");

// The audit checks that libc.so.6 exports both names at the same address.
// Use the strong alias so the call reaches the original glibc implementation.
extern int __libc_mallopt(int, int);

int mallopt(int option, int value) {
    int result = __libc_mallopt(option, value);
    int saved = errno;
    int32_t event[] = {option, value, result};
    if (write(STDERR_FILENO, event, sizeof(event)) != (ssize_t)sizeof(event)) {
        _exit(125);
    }
    errno = saved;
    return result;
}
