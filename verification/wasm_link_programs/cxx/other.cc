#include "shared.h"
static Noisy second("second");
struct Circle final : Shape {
  double area() const override { return 3; }
};
std::vector<std::unique_ptr<Shape>> make_shapes() {
  std::vector<std::unique_ptr<Shape>> shapes;
  shapes.push_back(std::make_unique<Square>(1.5));
  shapes.push_back(std::make_unique<Circle>());
  return shapes;
}
int *other_counter() { return &Counter<int>::value; }
int other_once() { return once() * 10; }
static int computed = other_once() + 1;
int other_value() { return computed; }
