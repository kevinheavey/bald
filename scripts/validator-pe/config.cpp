// The compiler adds msvcrt and oldnames before these requests.
#pragma comment(lib, "startup")
#pragma comment(lib, "kernel32")
#pragma comment(lib, "codec")
#pragma comment(lib, "auxil")
#ifdef TUNED
#pragma comment(linker, "/alternatename:config=tunedval")
#else
#pragma comment(linker, "/alternatename:config=fallback")
#endif

extern "C" {
int alias();
int seed() { return SEED; }
int replacement() { return 3; }
int fallback() { return 1; }
int tunedval() { return 2; }
int state = 1;

// Each intentional order and alias choice has a known compression level.
// An unexpected state must fail deflateInit2, including skipped constructors.
int level() {
    switch (state) {
    case 53: case 59: return 1;
    case 57: case 55: return 9;
    case 58: case 61: case 73: return 6;
    default: return 99;
    }
}
}

struct Initial {
    Initial() { state = 10 * state + alias(); }
};
static Initial first;
