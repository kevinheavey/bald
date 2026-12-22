// A C program that uses much of the C library.
#include <errno.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "words.h"

static int compare(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static void leave(void) { puts("leaving"); }
__attribute__((constructor)) static void enter(void) { puts("entering"); }
__attribute__((destructor)) static void finish(void) { puts("finished"); }

int main(int argc, char **argv) {
  atexit(leave);
  for (int i = 1; i < argc; i++) printf("argument %s\n", argv[i]);
  printf("environment %s\n", getenv("CORPUS"));
  char *sorted[WORDS];
  memcpy(sorted, words, sizeof sorted);
  qsort(sorted, WORDS, sizeof *sorted, compare);
  for (int i = 0; i < WORDS; i++) printf("%s%c", sorted[i], i + 1 < WORDS ? ' ' : '\n');
  printf("%5d|%-5s|%08.3f|%x|%lld\n", 42, "ab", acos(-1), 48879, 1LL << 40);
  printf("%.6f %.6f %d\n", sqrt(2), pow(2, 0.5), (int)strtol("-77", 0, 10));

  char *block = 0;
  size_t size = 0;
  for (int i = 0; i < 12; i++) {
    size = size * 2 + 100;
    block = realloc(block, size);
    if (!block) return 1;
    memset(block + size / 2, i, size - size / 2);
  }
  printf("allocated %zu %d\n", size, block[size - 1]);
  free(block);

  FILE *f = fopen("/work/scratch.txt", "w+");
  if (!f) return 2;
  fprintf(f, "line %d\n", total_length());
  rewind(f);
  char line[32];
  printf("read back %s", fgets(line, sizeof line, f));
  fclose(f);
  remove("/work/scratch.txt");
  printf("missing file: %s\n", fopen("/work/none", "r") ? "found" : strerror(errno));
  return 3;
}
