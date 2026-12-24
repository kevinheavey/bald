// Exceptions are thrown and caught on a stack that is not the thread's own.
#include <boost/context/fiber.hpp>
#include <iostream>
#include <stdexcept>
namespace ctx = boost::context;
int main() {
    int sum = 0;
    ctx::fiber f{[&](ctx::fiber &&back) {
        for (int i = 0; i < 5; i++) {
            try {
                throw std::runtime_error("x");
            } catch (const std::exception &) {
                sum += i;
            }
            back = std::move(back).resume();
        }
        return std::move(back);
    }};
    while (f) f = std::move(f).resume();
    std::cout << sum << '\n';
    return sum != 10;
}
