#include <stdio.h>
#include <string.h>
#include <zstd.h>
int main(void) {
    static char in[400000], mid[500000], out[400000];
    for (int i = 0; i < 400000; i++) in[i] = (char)(i * i >> 9);
    ZSTD_CCtx *c = ZSTD_createCCtx();
    size_t threads = ZSTD_CCtx_setParameter(c, ZSTD_c_nbWorkers, 2);
    size_t m = ZSTD_compress2(c, mid, sizeof mid, in, sizeof in);
    if (ZSTD_isError(m)) return 1;
    printf("%s %d %zu\n", ZSTD_versionString(), ZSTD_isError(threads), m);
    ZSTD_freeCCtx(c);
    puts(ZSTD_getErrorName(ZSTD_decompress(out, 10, mid, m)));
    return ZSTD_decompress(out, sizeof out, mid, m) != sizeof in || memcmp(in, out, sizeof in);
}
