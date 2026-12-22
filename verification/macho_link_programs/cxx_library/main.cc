#include <algorithm>
#include <any>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <typeinfo>
#include <unordered_map>
#include <vector>
struct Trace { const char *n; ~Trace() { std::cout << "~" << n << "\n"; } };
struct Base { virtual ~Base() {} virtual int f() const { return 1; } };
struct Left : virtual Base { int f() const override { return 2; } };
struct Right : virtual Base {};
struct Both : Left, Right { int f() const override { return 4; } };
struct Custom : std::runtime_error { int code; Custom(int c) : runtime_error("custom"), code(c) {} };
thread_local std::string local = "main";
static Trace global{"global"};
std::once_flag once;
std::string join(const std::vector<std::string> &);
[[gnu::noinline]] static void deep(int n) { Trace t{"deep"}; if (n == 0) throw Custom(7); deep(n - 1); }
int main() {
    std::map<std::string, std::vector<int>> m;
    for (int i = 0; i < 9; i++) m[std::to_string(i % 3)].push_back(i);
    for (auto &[k, v] : m) std::cout << k << ":" << v.size() << ",";
    std::cout << std::setprecision(8) << 3.14159265358979 << std::hex << 255 << std::dec << std::endl;
    std::unordered_map<std::string, std::unique_ptr<Base>> u;
    u["a"] = std::make_unique<Both>();
    Right *r = dynamic_cast<Right *>(u["a"].get());
    std::cout << u["a"]->f() << (r != nullptr) << (typeid(*u["a"]) == typeid(Both)) << "\n";
    try { deep(1); } catch (const std::logic_error &) { std::cout << "wrong\n"; } catch (const std::exception &e) { std::cout << e.what() << dynamic_cast<const Custom &>(e).code << "\n"; }
    try { std::vector<int>().at(3); } catch (const std::out_of_range &) { std::cout << "range\n"; }
    try { std::any_cast<int>(std::any(1.5)); } catch (const std::bad_any_cast &) { std::cout << "any\n"; }
    std::string seen;
    std::exception_ptr caught;
    std::thread t([&] {
        std::call_once(once, [] { std::cout << "once\n"; });
        local += "-thread";
        seen = local;
        try { throw Custom(3); } catch (...) { caught = std::current_exception(); }
    });
    t.join();
    std::call_once(once, [] { std::cout << "twice\n"; });
    try { std::rethrow_exception(caught); } catch (const Custom &c) { std::cout << seen << local << c.code << "\n"; }
    std::cout << std::regex_replace(std::string("a1b22"), std::regex("[0-9]+"), "#") << join({"x", "y", "z"}) << "\n";
    std::ofstream("/no/such/file") << "ignored";
    std::ostringstream o;
    o << std::setw(5) << std::left << "ab" << "|";
    std::cout << o.str() << "\n";
    return 9;
}
