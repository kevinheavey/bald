#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <typeinfo>
#include <vector>

struct Base {
    virtual ~Base();
    virtual int f(int);
};
struct Middle : virtual Base {
    int v = 3;
    int f(int) override;
};
struct Derived : Middle, std::runtime_error {
    Derived() : runtime_error("derived") {}
    int f(int) override;
};
extern thread_local std::string text;
extern thread_local int unwound;
template <class T> T &once() {
    static T t{};
    return t;
}
void thrower(int);
int catcher(void (*)(int), int);
int &library_once();
std::string &library_text();
const std::type_info &library_type();
struct Local : Derived {
    int f(int x) override { return Derived::f(x) + 1; }
};

static int bad;
#define CHECK(e) \
    do { \
        if (!(e)) { \
            std::cout << "failed: " #e "\n"; \
            bad++; \
        } \
    } while (0)

int main() {
    CHECK(catcher(thrower, 0) == 'd');
    CHECK(catcher(thrower, 1) == 's');
    CHECK(catcher(thrower, 2) == 7);
    CHECK(unwound == 3);
    try {
        thrower(0);
    } catch (Middle &m) {
        CHECK(m.f(5) == 13);
        CHECK(typeid(m) == library_type() && typeid(m) == typeid(Derived));
        CHECK(dynamic_cast<Derived *>(&m) && !dynamic_cast<Local *>(&m));
    }
    Base *b = new Local;
    CHECK(b->f(1) == 6 && dynamic_cast<Middle *>(b)->v == 3);
    delete b;
    CHECK(&once<int>() == &library_once());
    CHECK(&text == &library_text() && text == "per thread");
    std::thread([] {
        text += "!";
        CHECK(library_text() == "per thread!" && unwound == 0);
        CHECK(catcher(thrower, 1) == 's');
    }).join();
    CHECK(text == "per thread");
    try {
        std::vector<int>().at(4);
        CHECK(false);
    } catch (const std::out_of_range &) {
    }
    std::cout << (bad ? "bad" : "ok") << std::endl;
    return bad;
}
