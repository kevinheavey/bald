#include "pr122515-size.h"

typedef struct {
  int num;
  int foo[BALD_ARCHIVE_ELEMENTS];
} A_1;

A_1 a1_1 = {1};
A_1 a2_1 = {2};

int bar_1 (int i)
{
  return i++;
}
