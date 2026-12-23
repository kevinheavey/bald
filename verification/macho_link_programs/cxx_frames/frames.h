// The compact encodings cannot describe a function with this directive, which
// only says that no arguments are on the stack. So its record is in __eh_frame.
#define DWARF __asm__ volatile(".cfi_escape 0x2e, 0x00")

extern "C" int printf(const char *, ...);

struct Note {
    const char *name;
    ~Note() { printf("leave %s\n", name); }
};

struct Other {};

void fail(int code);
int second(int code);

// Both files have a copy, and one of them goes with its record.
template <typename T> __attribute__((noinline)) T shared(T code) {
    DWARF;
    Note note{"shared"};
    fail(code);
    return code;
}
