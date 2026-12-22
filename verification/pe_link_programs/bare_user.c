#include "bare.h"
API int level;
API int raise_level(int);
int (*const pointer)(int) = raise_level;
void start(void) {
    number("level", level);
    number("raised", raise_level(4));
    level = 20;
    number("raised", pointer(1));
    ExitProcess(0);
}
