#include "objects.h"
#include <algorithm>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <typeinfo>
#include <vector>
struct Global {
    std::string name;
    Global(const char *name) : name(name) { std::cout << "+" << name << std::endl; }
    ~Global() { std::cout << "-" << name << std::endl; }
};
static Global one("one"), two("two");
struct Circle : Shape {
    int area() const override { return 3; }
    Circle() { alive++; }
};
template <class T> struct Holder { static std::vector<T> items; };
template <class T> std::vector<T> Holder<T>::items{T(1), T(2)};
static Global &lazy() { static Global g("lazy"); return g; }

int main() {
    std::map<std::string, int> counts;
    std::istringstream words("b a c b a b");
    for (std::string w; words >> w;) counts[w]++;
    for (auto &[w, n] : counts) std::cout << w << n << " ";
    std::cout << Holder<double>::items.size() << std::endl;
    {
        std::vector<std::unique_ptr<Shape>> shapes;
        shapes.emplace_back(square(5));
        shapes.emplace_back(new Circle);
        for (auto &s : shapes) std::cout << s->area() << " " << (dynamic_cast<Circle *>(s.get()) != nullptr) << std::endl;
        std::cout << Shape::alive << std::endl;
    }
    std::cout << Shape::alive << std::endl;
    try { fail(2); }
    catch (const Error &e) { std::cout << e.what() << " " << e.code << std::endl; }
    std::cout << guarded([] { throw std::logic_error("from main"); }) << std::endl;
    std::cout << guarded([] { throw 9; }) << std::endl;
    try {
        try { std::vector<int>().at(3); }
        catch (const std::out_of_range &) { std::cout << "range" << std::endl; throw; }
    } catch (const std::exception &e) { std::cout << (typeid(e) == typeid(std::out_of_range)) << std::endl; }
    lazy();
    return 3;
}
