// Ordinary C++: streams, containers, virtual calls, templates and statics.
#include <algorithm>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>
#include "shared.h"

static Noisy global("global");
static int from_other = other_value();  // The other file is initialized later.

int main() {
  std::map<std::string, int> counts;
  for (auto word : {"one", "two", "two", "three", "three", "three"}) counts[word]++;
  for (auto &[word, n] : counts) std::cout << word << ' ' << n << '\n';
  std::unordered_map<int, std::string> names{{1, "a"}, {2, "b"}, {3, "c"}};
  std::vector<int> keys;
  for (auto &entry : names) keys.push_back(entry.first);
  std::sort(keys.begin(), keys.end(), std::greater<int>());
  for (int key : keys) std::cout << names[key];
  std::cout << '\n';
  auto shapes = make_shapes();
  for (auto &pointer : shapes) {
    Shape &shape = *pointer;
    std::cout << shape.name() << ' ' << shape.area();
    if (auto *square = dynamic_cast<Square *>(&shape)) std::cout << " side " << square->side;
    std::cout << ' ' << typeid(shape).name() << '\n';
  }
  std::cout << "one instance " << (&Counter<int>::value == other_counter()) << '\n';
  Counter<int>::value++;
  std::cout << "shared static " << once() + other_once() << ' ' << Counter<int>::value << '\n';
  std::cout << "early read " << from_other << '\n';
  std::function<int(int)> add = [n = 5](int x) { return x + n; };
  std::cout << "closure " << add(3) << std::endl;
  return 4;
}
