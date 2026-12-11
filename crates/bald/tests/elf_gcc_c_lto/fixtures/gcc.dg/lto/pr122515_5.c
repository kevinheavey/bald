#include "pr122515-size.h"

typedef struct {
  int num;
  int foo[BALD_ARCHIVE_ELEMENTS];
} A_5;

A_5 a1_5 = {1};
A_5 a2_5 = {2};

int bar_5 (int i)
{
  return i++;
}
