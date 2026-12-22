#include <numeric>
#include <string>
#include <vector>
std::string join(const std::vector<std::string> &v) {
    return std::accumulate(v.begin(), v.end(), std::string("="), [](std::string a, const std::string &b) { return a + b; });
}
