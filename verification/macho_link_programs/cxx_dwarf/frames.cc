#include "frames.h"
int bottom(int n) {
    DWARF;
    Guard g{"bottom"};
    if (n == 2) throw 7;
    if (n == 3) throw 8L;
    return n;
}
int middle(int n) { Guard g{"middle"}; return shared(n) + shared(0); }
