// A native caller forces extraction of /GL code from just one package.
#include <stdio.h>
#include <string.h>
#include <zlib.h>

int main(void) {
    if (strcmp(zlibVersion(), ZLIB_VERSION)) return 1;
    puts("verified");
    return 0;
}
