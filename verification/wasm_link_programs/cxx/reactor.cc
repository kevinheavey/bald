// A library with constructors, which `_initialize` runs before any call.
#include <map>
#include <string>
static std::map<std::string, int> table{{"one", 1}, {"two", 2}};
struct Counter {
  int n = 40;
  Counter() { n += int(table.size()); }
};
static Counter counter;
extern "C" {
__attribute__((export_name("size"))) int size() { return int(table.size()); }
__attribute__((export_name("next"))) int next() { return ++counter.n; }
}
