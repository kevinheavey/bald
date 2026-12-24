#include <bzlib.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    char in[4000], mid[8000], out[4000];
    unsigned m = sizeof mid, o = sizeof out;
    for (int i = 0; i < 4000; i++) in[i] = (char)(i * i >> 5);
    if (BZ2_bzBuffToBuffCompress(mid, &m, in, sizeof in, 9, 0, 0) || BZ2_bzBuffToBuffDecompress(out, &o, mid, m, 0, 0)) return 1;
    printf("%s %u\n", BZ2_bzlibVersion(), m);
    return memcmp(in, out, o);
}
