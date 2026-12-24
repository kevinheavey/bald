#include <lz4.h>
#include <lz4hc.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    char in[4000], mid[8000], out[4000];
    for (int i = 0; i < 4000; i++) in[i] = (char)(i * i >> 9);
    int fast = LZ4_compress_default(in, mid, sizeof in, sizeof mid);
    int m = LZ4_compress_HC(in, mid, sizeof in, sizeof mid, LZ4HC_CLEVEL_MAX);
    printf("%s %d %d\n", LZ4_versionString(), fast, m);
    return LZ4_decompress_safe(mid, out, m, sizeof out) != 4000 || memcmp(in, out, sizeof in);
}
