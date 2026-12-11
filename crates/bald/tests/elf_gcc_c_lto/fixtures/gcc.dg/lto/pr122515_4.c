#include "pr122515-size.h"

typedef struct {
  int num;
  int foo[BALD_ARCHIVE_ELEMENTS];
} A_4;

A_4 a1_4 = {1};
A_4 a2_4 = {2};

int bar_4 (int i)
{
  return i++;
}
