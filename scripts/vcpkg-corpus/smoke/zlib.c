#include <stdio.h>
#include <string.h>
#include <zlib.h>
int main(void) {
    unsigned char in[4000], mid[5000], out[4000];
    uLongf m = sizeof mid, o = sizeof out;
    for (int i = 0; i < 4000; i++) in[i] = (unsigned char)(i * i >> 5);
    if (compress2(mid, &m, in, sizeof in, 9) || uncompress(out, &o, mid, m) || memcmp(in, out, o)) return 1;
    printf("%s %lu %lx\n", zlibVersion(), m, crc32(0, in, sizeof in));
    return uncompress(out, &o, in, 100) != Z_DATA_ERROR;
}
