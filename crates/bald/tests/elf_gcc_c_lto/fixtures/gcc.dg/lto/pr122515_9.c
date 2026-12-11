#include "pr122515-size.h"

typedef struct {
  int num;
  int foo[BALD_ARCHIVE_ELEMENTS];
} A_9;

A_9 a1_9 = {1};
A_9 a2_9 = {2};

int bar_9 (int i)
{
  return i++;
}
