#include "frames.h"

__attribute__((noinline)) void fail(int code) {
    DWARF;
    Note note{"fail"};
    if (code)
        throw code;
}

int second(int code) {
    DWARF;
    try {
        Note note{"second"};
        return shared(code);
    } catch (const Other &) {
        printf("wrong handler\n");
        return 0;
    } catch (int caught) {
        printf("second caught %d\n", caught);
        return caught * 10;
    }
}
