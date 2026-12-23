/* Functions with every kind of frame, and a stack walk over them. */
#include <stdio.h>
#include <windows.h>
typedef int (*Step)(int);
int vectors(int, Step);
int variable(int, Step);
int large(int, Step);
int assembled(int, Step);
