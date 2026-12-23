#include "throws.h"
int elsewhere(int depth) {
    try {
        return throwing<2>(depth);
    } catch (Tagged<1> &) {
        return -1;
    } catch (const std::exception &e) {
        std::printf("elsewhere %s\n", e.what());
        throw;
    }
}
void *address() { return reinterpret_cast<void *>(translate); }
// Nothing calls this. Its tables may go with it.
int forgotten(int n) {
    Note note("forgotten");
    return elsewhere(n);
}
