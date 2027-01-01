// A DWARF fixture with a symbol, an array type, line records and REL
// addends on i386 and ARM. It only needs compilation, never a sysroot.
struct Element {
    int value;
    unsigned code;
    long long timestamp;
};

struct Element objects[2048];

int sum(unsigned end) {
    int n = 0;
    for (unsigned i = 0; i < end && i < 2048; i++) {
        n += objects[i].value;
    }
    return n;
}
