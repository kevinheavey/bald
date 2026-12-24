#include <iostream>
#include <pugixml.hpp>
int main() {
    pugi::xml_document d;
    if (!d.load_string("<a><b n='1'/><b n='2'>x</b></a>")) return 1;
    for (auto n : d.select_nodes("//b[@n>1]")) std::cout << n.node().child_value() << '\n';
    try {
        d.select_nodes("//b[");
    } catch (const pugi::xpath_exception &e) {
        std::cout << "caught " << e.what() << '\n';
        return 0;
    }
    return 2;
}
