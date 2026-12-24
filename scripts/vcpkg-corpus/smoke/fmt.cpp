#include <fmt/chrono.h>
#include <fmt/color.h>
#include <fmt/format.h>
#include <fmt/ranges.h>
#include <vector>
int main() {
    fmt::print("{:>8.3f} {:#x} {} {}\n", 3.14159, 255, std::vector{1, 2, 3}, fmt::format("{:%H:%M}", std::chrono::seconds(4000)));
    try {
        fmt::print(fmt::runtime("{:d}\n"), "text");
    } catch (const fmt::format_error &e) {
        fmt::print("caught {}\n", e.what());
        return 0;
    }
    return 1;
}
