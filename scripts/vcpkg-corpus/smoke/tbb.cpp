#include <iostream>
#include <stdexcept>
#include <tbb/parallel_for.h>
#include <tbb/parallel_reduce.h>
int main() {
    long sum = tbb::parallel_reduce(tbb::blocked_range<long>(0, 100000), 0L,
        [](auto &r, long s) { for (long i = r.begin(); i != r.end(); i++) s += i % 7; return s; }, std::plus<>());
    try {
        tbb::parallel_for(0, 1000, [](int i) { if (i == 500) throw std::runtime_error("from a worker"); });
    } catch (const std::exception &e) {
        std::cout << sum << ' ' << e.what() << '\n';
        return 0;
    }
    return 1;
}
