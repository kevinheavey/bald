#include <iostream>
#include <yaml-cpp/yaml.h>
int main() {
    auto n = YAML::Load("a: [1, 2, {b: text}]");
    std::cout << n["a"][2]["b"].as<std::string>() << '\n';
    try {
        n["a"][0].as<YAML::Node>();
        n["a"][2]["b"].as<int>();
    } catch (const YAML::BadConversion &e) {
        std::cout << e.what() << '\n';
        return 0;
    }
    return 1;
}
