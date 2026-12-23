#include "frames.h"

// Unused, so -dead_strip drops the only record that refers to its strings.
__attribute__((noinline)) int unused(int code) {
    DWARF;
    Note note{"unused"};
    fail(code);
    return code;
}

// Needs no record of its own kind.
__attribute__((noinline)) int plain(int code) {
    Note note{"plain"};
    return shared(code) + 1;
}

__attribute__((noinline)) int first(int code) {
    DWARF;
    try {
        return plain(code);
    } catch (int caught) {
        printf("first caught %d\n", caught);
        return caught;
    }
}

int main() {
    int sum = first(3);
    sum += second(4);
    try {
        shared(0);
        shared(5);
    } catch (int caught) {
        sum += caught;
    }
    printf("sum %d\n", sum);
    return 0;
}
