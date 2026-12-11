#include "pr122515-size.h"

typedef struct {
  int num;
  int foo[BALD_ARCHIVE_ELEMENTS];
} A_3;

A_3 a1_3 = {1};
A_3 a2_3 = {2};

int bar_3 (int i)
{
  return i++;
}
