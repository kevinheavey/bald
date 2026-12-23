#include "frames.h"
[[gnu::noinline]] int catcher(int n) {
    DWARF;
    try { return middle(n); } catch (int e) { return e * 100; }
}
// The compact kind, between functions with records in __eh_frame.
[[gnu::noinline]] int plain(int n) {
    try { return catcher(n); } catch (long e) { return (int)e; }
}
extern "C" __attribute__((visibility("default"))) int unused(int n) { DWARF; Guard g{"unused"}; return middle(n) + 9; }
int main() { DWARF; printf("%d %d %d\n", plain(1), plain(2), plain(3)); return shared(0); }
