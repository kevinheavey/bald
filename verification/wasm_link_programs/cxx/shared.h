#include <iostream>
#include <memory>
#include <string>
#include <vector>
struct Shape {
  virtual ~Shape() = default;
  virtual double area() const = 0;
  virtual std::string name() const { return "shape"; }
};
struct Square : Shape {
  double side;
  explicit Square(double s) : side(s) {}
  double area() const override { return side * side; }
  std::string name() const override { return "square"; }
};
template <class T> struct Counter { static inline T value = 10; };
struct Noisy {
  const char *name;
  explicit Noisy(const char *n) : name(n) { std::cout << "make " << name << '\n'; }
  ~Noisy() { std::cout << "drop " << name << '\n'; }
};
// Both files have a copy, and must agree on its static variable.
inline int once() {
  static int n = [] { std::cout << "initialized once\n"; return 1; }();
  return n++;
}
std::vector<std::unique_ptr<Shape>> make_shapes();
int *other_counter();
int other_once();
int other_value();
