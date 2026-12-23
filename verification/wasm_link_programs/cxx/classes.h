#include <cstdio>
#include <functional>
#include <string>
#include <typeinfo>
extern const char *order[];
// The compiler could run constructors that touch nothing volatile, and change their order.
extern volatile int ordered;
struct Record {
  explicit Record(const char *name) {
    order[ordered] = name;
    ordered = ordered + 1;
  }
};
// Each file has a copy of everything inline here, and one of each must win.
inline Record inline_record("inline");
template <int N> struct Numbered { static Record record; };
template <int N> Record Numbered<N>::record("template");
template <class T> T twice(T x) {
  static int calls;
  return x + x + T(++calls);
}
extern template int twice(int);

struct Animal {
  int legs = 4;
  virtual ~Animal() = default;
  virtual Animal *self() { return this; }
  virtual int count() const { return legs; }
};
struct Swimmer : virtual Animal {
  int fins = 2;
  int count() const override { return legs + fins; }
};
struct Flyer : virtual Animal {
  int wings = 1;
  int count() const override { return legs + wings; }
};
// The base classes are at different offsets, so calls through them need thunks.
struct Duck : Swimmer, Flyer {
  Duck();
  ~Duck() override;
  Duck *self() override;
  int count() const override;
};
struct Stone;
using Count = int (Animal::*)() const;
Animal *make_duck();
Flyer *as_flyer(Animal *);
Count counter();
const std::type_info &duck_type();
bool same_function(int (*)(int));
std::function<std::string(int)> formatter(std::string prefix);
extern thread_local int per_thread;
int next_per_thread();
__attribute__((weak)) int optional_part(int);
__attribute__((weak)) int replaceable() { return 1; }
