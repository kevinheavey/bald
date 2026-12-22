#include "library.h"
static void raise(int n) { throw Special(n); }
int main() {
    /* Thrown there and caught here, then thrown here through the library. */
    try { fail(2); } catch (const Problem &p) { printf("caught %d\n", p.code); }
    try { through(raise); } catch (const Special &p) { printf("caught %d\n", p.code); }
    shared_static() = 2;
    shared_inline = 30;
    library_local = 4;
    printf("%d\n", library_view());
    return 0;
}
