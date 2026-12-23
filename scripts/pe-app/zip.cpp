// A single-member gzip filter. The two template instantiations have separate
// COMDAT code, runtime function records and unwind instructions.
#include "zlib.h"

extern "C" {
int level(void);
// Plain CRT declarations exercise linker-generated import thunks.
void *calloc(unsigned long long, unsigned long long);
void free(void *);
__declspec(dllimport) void *GetStdHandle(unsigned);
__declspec(dllimport) int WriteFile(void *, const void *, unsigned, unsigned *, void *);
__declspec(dllimport) int ReadFile(void *, void *, unsigned, unsigned *, void *);
}

void *alloc(void *, unsigned n, unsigned size) { return calloc(n, size); }
void release(void *, void *p) { free(p); }

template<bool Pack> int stream() {
    z_stream z = {};
    z.zalloc = alloc;
    z.zfree = release;
    int rc = Pack ? deflateInit2(&z, level(), Z_DEFLATED, 31, 8, Z_DEFAULT_STRATEGY)
                  : inflateInit2(&z, 31);
    if (rc != Z_OK)
        return 2;
    unsigned char in[1024], out[1024];
    unsigned got, wrote;
    do {
        if (!ReadFile(GetStdHandle(-10), in, sizeof in, &got, nullptr))
            return 5;
        z.next_in = in;
        z.avail_in = got;
        do {
            z.next_out = out;
            z.avail_out = sizeof out;
            rc = Pack ? deflate(&z, got ? Z_NO_FLUSH : Z_FINISH) : inflate(&z, Z_NO_FLUSH);
            if (rc != Z_OK && rc != Z_STREAM_END)
                return 3;
            unsigned n = sizeof out - z.avail_out;
            if (n && (!WriteFile(GetStdHandle(-11), out, n, &wrote, nullptr) || wrote != n))
                return 4;
        } while (rc != Z_STREAM_END && (z.avail_in || (Pack && !got)));
    } while (rc != Z_STREAM_END);
    return Pack ? deflateEnd(&z) : inflateEnd(&z);
}

int main(int argc, char **argv) {
    if (argc != 2)
        return 1;
#ifndef DECODE_ONLY
    if (argv[1][0] == 'c')
        return stream<true>();
#endif
    if (argv[1][0] == 'd')
        return stream<false>();
    return 1;
}
