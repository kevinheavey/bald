/* Compress and restore the same text with four libraries. */
#include <brotli/decode.h>
#include <brotli/encode.h>
#include <lz4hc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>
#include <zstd.h>

enum { SIZE = 300000, ROOM = 400000 };
static char text[SIZE], packed[ROOM], restored[SIZE];

static void report(const char *name, size_t size) {
  printf("%s %zu %s\n", name, size, memcmp(text, restored, SIZE) ? "BAD" : "good");
  memset(restored, 0, SIZE);
}

int main(void) {
  unsigned seed = 1;
  for (int i = 0; i < SIZE; i++) {
    seed = seed * 1103515245 + 12345;
    text[i] = i % 7 ? "linker "[(i + (seed >> 28)) % 7] : 'a' + (seed >> 16) % 26;
  }
  for (int level = 1; level <= 9; level += 4) {
    uLongf n = ROOM, m = SIZE;
    if (compress2((Bytef *)packed, &n, (Bytef *)text, SIZE, level)) abort();
    if (uncompress((Bytef *)restored, &m, (Bytef *)packed, n)) abort();
    report("zlib", n);
  }
  for (int level = -3; level <= 19; level += 4) {
    size_t n = ZSTD_compress(packed, ROOM, text, SIZE, level);
    if (ZSTD_isError(ZSTD_decompress(restored, SIZE, packed, n))) abort();
    report("zstd", n);
  }
  int n = LZ4_compress_default(text, packed, SIZE, ROOM);
  LZ4_decompress_safe(packed, restored, n, SIZE);
  report("lz4", n);
  n = LZ4_compress_HC(text, packed, SIZE, ROOM, 12);
  LZ4_decompress_safe(packed, restored, n, SIZE);
  report("lz4hc", n);
  for (int quality = 1; quality <= 11; quality += 5) {
    size_t n = ROOM, m = SIZE;
    if (!BrotliEncoderCompress(quality, 22, BROTLI_MODE_TEXT, SIZE, (uint8_t *)text, &n, (uint8_t *)packed)) abort();
    if (!BrotliDecoderDecompress(n, (uint8_t *)packed, &m, (uint8_t *)restored)) abort();
    report("brotli", n);
  }
}
