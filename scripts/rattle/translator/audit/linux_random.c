// Keep the output limited to lengths and error codes.
#include <errno.h>
#include <stdio.h>
#include <sys/random.h>

int main(void) {
    unsigned char buf[17];
    printf("empty %zd\n", getrandom(buf, 0, 0));
    for (int i = 0; i < 4; ++i)
        printf("%zd\n", getrandom(buf, sizeof buf, 0));
    errno = 0;
    ssize_t bad = getrandom(buf, sizeof buf, 0x80000000u);
    int saved = errno;
    printf("%zd %d\n", bad, saved);
    return 0;
}
