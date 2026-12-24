#include <iostream>
#include <re2/re2.h>
int main() {
    std::string s;
    int n = 0;
    bool ok = RE2::FullMatch("ruby:1234", "(\\w+):(\\d+)", &s, &n);
    std::cout << ok << s << n << '\n';
    return !ok;
}
