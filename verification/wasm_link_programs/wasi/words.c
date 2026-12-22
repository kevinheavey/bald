#include <string.h>
#include "words.h"
char *const words[WORDS] = {"pear", "apple", "fig", "quince", "banana"};
int total_length(void) {
  int n = 0;
  for (int i = 0; i < WORDS; i++) n += strlen(words[i]);
  return n;
}
