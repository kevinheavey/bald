#include "objects.h"
#include <iostream>
Error::Error(int code) : std::runtime_error("error " + std::to_string(code)), code(code) {}
Error::~Error() {}
int Shape::alive;
Shape::~Shape() { alive--; }
struct Square : Shape {
    int side;
    Square(int side) : side(side) { alive++; }
    int area() const override { return side * side; }
};
Shape *square(int side) { return new Square(side); }
struct Trace {
    int depth;
    ~Trace() { std::cout << "unwind " << depth << std::endl; }
};
void fail(int depth) {
    Trace t{depth};
    if (!depth) throw Error(17);
    fail(depth - 1);
}
int guarded(void (*f)()) {
    try { f(); }
    catch (const std::exception &e) { std::cout << "library caught " << e.what() << std::endl; return 1; }
    catch (int n) { return n; }
    return 0;
}
