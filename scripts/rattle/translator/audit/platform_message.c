// Only for untimed checks of these three private drivers. Record each
// buffer size and inject an encoding error on a chosen attempt.
#include <errno.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int snprintf(char *restrict dst, size_t n, const char *restrict fmt, ...) {
    const int long_fmt = !strcmp(fmt, "%04096lu");
    const int short_fmt = !strcmp(fmt, "%lu/%016lx/%lu/%lu/%lu/%lu/%lu/%lu/%%");
    if (long_fmt || short_fmt) {
        char step = n == 256 ? (long_fmt ? 'L' : 'S') : (n == 4097 && long_fmt ? 'R' : '?');
        if (write(STDERR_FILENO, &step, 1) != 1)
            _exit(90);
        const char *fail = getenv("MESSAGE_TEST_FAIL");
        if (fail && *fail == step) {
            errno = EILSEQ;
            return -1;
        }
    }
    va_list ap;
    va_start(ap, fmt);
    int result = vsnprintf(dst, n, fmt, ap);
    va_end(ap);
    return result;
}
