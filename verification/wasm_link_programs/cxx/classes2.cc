#include "classes.h"
static Record other("other file");
__attribute__((init_priority(250))) static Record second("250");
template struct Numbered<1>;
template struct Numbered<2>;
template int twice(int);
Duck::Duck() { puts("make duck"); }
Duck::~Duck() { puts("drop duck"); }
Duck *Duck::self() { return this; }
int Duck::count() const { return legs * 100 + fins * 10 + wings; }
Animal *make_duck() { return new Duck; }
Flyer *as_flyer(Animal *animal) { return dynamic_cast<Flyer *>(animal); }
Count counter() { return &Animal::count; }
const std::type_info &duck_type() { return typeid(Duck); }
bool same_function(int (*f)(int)) { return f == twice<int>; }
std::function<std::string(int)> formatter(std::string prefix) {
  return [prefix](int n) { return prefix + std::to_string(n); };
}
thread_local int per_thread = 41;
int next_per_thread() { return ++per_thread; }
