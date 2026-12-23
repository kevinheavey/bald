// Use several C++ libraries together. Errors in most of them are exceptions.
#include <fmt/chrono.h>
#include <fmt/format.h>
#include <fmt/ranges.h>
#include <iostream>
#include <map>
#include <nlohmann/json.hpp>
#include <pugixml.hpp>
#include <re2/re2.h>
#include <re2/set.h>
#include <regex>
#include <simdjson.h>
#include <sstream>

int main() {
  auto j = nlohmann::json::parse(R"({"name": "linker", "list": [1, 2.5, null, true], "deep": {"x": [[]]}})");
  j["list"].push_back("é");
  fmt::print("{}\n", j.dump());
  try {
    (void)nlohmann::json::parse("[1, 2");
  } catch (const nlohmann::json::parse_error &e) {
    fmt::print("json: {}\n", e.what());
  }
  try {
    (void)j.at("absent");
  } catch (const std::exception &e) {
    fmt::print("json: {}\n", e.what());
  }

  pugi::xml_document doc;
  doc.load_string("<a><b id='1'>one</b><b id='2'>two</b></a>");
  for (auto node : doc.select_nodes("//b[@id > 1]")) fmt::print("xml: {}\n", node.node().child_value());
  try {
    (void)doc.select_nodes("//b[");
  } catch (const pugi::xpath_exception &e) {
    fmt::print("xml: {}\n", e.what());
  }

  std::string word;
  int number;
  if (RE2::FullMatch("wasm-23", R"((\w+)-(\d+))", &word, &number)) fmt::print("re2: {} {}\n", word, number);
  RE2::Set set(RE2::DefaultOptions, RE2::UNANCHORED);
  for (auto p : {"lin", "ker$", "^x"}) set.Add(p, nullptr);
  set.Compile();
  std::vector<int> hits;
  set.Match("linker", &hits);
  std::sort(hits.begin(), hits.end());
  fmt::print("re2: {}\n", hits);
  try {
    std::regex bad("(");
  } catch (const std::regex_error &) {
    fmt::print("regex: refused\n");
  }

  simdjson::dom::parser parser;
  auto s = simdjson::padded_string(std::string(R"({"a": [10, 20, 30], "b": 1e3})"));
  int64_t sum = 0;
  simdjson::dom::element element = parser.parse(s);
  for (int64_t x : element["a"]) sum += x;
  fmt::print("simdjson: {} {}\n", sum, double(element["b"]));
  try {
    (void)double(element["c"]);
  } catch (const simdjson::simdjson_error &e) {
    fmt::print("simdjson: {}\n", e.what());
  }

  std::map<std::string, std::vector<double>> m{{"x", {1.5, 2}}, {"y", {}}};
  fmt::print("fmt: {} {:>8.3f} {:#x} {:%H:%M}\n", m, 3.14159, 255, std::chrono::seconds(3700));
  try {
    fmt::print(fmt::runtime("{:d}\n"), "text");
  } catch (const fmt::format_error &e) {
    fmt::print("fmt: {}\n", e.what());
  }
  std::ostringstream out;
  out.imbue(std::locale::classic());
  out << std::hexfloat << 0.1 << std::defaultfloat << ' ' << 1e100;
  std::cout << "streams: " << out.str() << std::endl;
}
