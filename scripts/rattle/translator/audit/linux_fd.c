// x86-64 Linux. Independently check the layout consumed by linux_fd.rs.
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/stat.h>

_Static_assert(F_GETFL == 3 && INT_MAX == 2147483647, "command and fd width");
_Static_assert(sizeof(struct stat) == 144, "stat size");
#define CHECK(field, start, bytes)                                                        \
    _Static_assert(offsetof(struct stat, field) == start &&                               \
                       sizeof(((struct stat *)0)->field) == bytes, "stat field " #field)
CHECK(st_dev, 0, 8);
CHECK(st_ino, 8, 8);
CHECK(st_mode, 24, 4);

int main(void) {
    struct stat st;
    int flags = fcntl(0, F_GETFL);
    if (flags < 0 || fstat(0, &st) != 0)
        return 1;
    printf("%d %ju %ju %ju\n", flags, (uintmax_t)st.st_dev, (uintmax_t)st.st_ino, (uintmax_t)st.st_mode);
    int bad_flags = fcntl(INT_MAX, F_GETFL);
    int flags_error = errno;
    int bad_stat = fstat(INT_MAX, &st);
    int stat_error = errno;
    printf("%d %d %d %d\n", bad_flags, flags_error, bad_stat, stat_error);
    return 0;
}
