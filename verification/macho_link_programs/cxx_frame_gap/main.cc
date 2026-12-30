// Exceptions pass through functions of an assembler file. Only __eh_frame has rules for them.
#include <stdio.h>

extern "C" {
void through_first(void (*f)());
void through_behind(void (*f)());
void through_later(void (*f)());
}

static int number;
static void thrower() { throw ++number; }

int main() {
    void (*all[])(void (*)()) = {through_first, through_behind, through_later};
    for (auto through : all) {
        try {
            through(thrower);
        } catch (int caught) {
            printf("caught %d\n", caught);
        }
    }
}
