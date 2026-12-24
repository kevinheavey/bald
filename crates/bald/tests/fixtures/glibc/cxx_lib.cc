#include <stdexcept>
#include <string>
#include <typeinfo>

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
Base::~Base() {}
int Base::f(int x) { return x; }
int Middle::f(int x) { return x + v; }
int Derived::f(int x) { return x * 2 + v; }

thread_local std::string text = "per thread";
thread_local int unwound = 0;
struct Guard {
    ~Guard() { unwound++; }
};
template <class T> T &once() {
    static T t{};
    return t;
}

void thrower(int k) {
    Guard g;
    if (k == 0) throw Derived();
    if (k == 1) throw std::string("s");
    if (k == 2) throw 7L;
}
int catcher(void (*f)(int), int k) {
    try {
        f(k);
    } catch (std::exception &e) {
        return e.what()[0];
    } catch (std::string &s) {
        return s[0];
    } catch (...) {
        try {
            throw;
        } catch (long l) {
            return l;
        }
    }
    return -1;
}
int &library_once() { return once<int>(); }
std::string &library_text() { return text; }
const std::type_info &library_type() { return typeid(Derived); }
