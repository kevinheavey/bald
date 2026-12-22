#include "shapes.h"
Shape::~Shape() { printf("~%s\n", "Shape"); }
const char *Cube::name() const { return "cube"; }
int other_file() { inline_variable++; return Counter<int>::next(); }
struct Guard { int n; ~Guard() { printf("guard %d\n", n); } };
void risky(int n) {
    Guard g{n};
    if (n == 0) throw Fatal(9);
    if (n == 7) throw 7;
    risky(n - 1);
}
