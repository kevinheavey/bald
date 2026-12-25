"""Compare the C++ spelling of names in the reference with `c++filt`, which has the code of GNU ld."""

import argparse
from pathlib import Path
import subprocess

import tempfile

from link_reference_tools import require, run

# Without optimization, all templates stay in the object with their names.
SOURCE = """
#include <algorithm>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <ranges>
#include <string>
#include <variant>
#include <vector>
struct S : std::enable_shared_from_this<S> { int a; std::string b; int call(int) const &; }; struct Heir : std::vector<int> { using vector::vector; };
template <class... T> auto sum(T... t) -> decltype((t + ...)) { return (t + ...); } template <class T> requires std::integral<T> T only(T t) { return t; }
template <class T, class U> auto pick(T t, U u) -> decltype(true ? t : u) { return t; } template <class T> auto at(T t) -> decltype(t[0], static_cast<int>(sizeof(T))) { return 0; }
template <auto V> int value() { return 1; } template <class T> int kinds(int (&)[2][3], T S::*, void (*const &)(T, ...)) { return sizeof(T); }
void none(int, ...) {} int S::call(int n) const & { return n; }
int main() {
  auto s = std::make_shared<S>(); std::map<std::string, std::vector<std::unique_ptr<S>>> m; m["x"].push_back(std::make_unique<S>()); std::function<int(int)> f = [&](int n) { return n; };
  std::variant<int, std::string, S> v = "a"; std::visit([](auto &&x) { return sizeof x; }, v); std::apply([](auto... x) { return (0 + ... + (int)sizeof(x)); }, std::tuple<int, char, const char *>{1, 'a', "b"});
  std::vector<int> z{3, 1}; std::ranges::sort(z, {}, [](int n) { return -n; }); for (int n : z | std::views::filter([](int n) { return n > 0; }) | std::views::transform([](int n) { return n * 2; })) f(n);
  int all[2][3]; return sum(1, 2.0, 3u) + only(3) + pick(1, 2.0) + at(z) + value<3>() + value<&S::call>() + value<&main>() + kinds<int>(all, &S::a, none) + Heir(3).size() + std::mem_fn(&S::a)(*s) + std::optional<S>()->a; }
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("demangle", type=Path, help="the compiled CppDemangleMain")
    parser.add_argument("files", nargs="*", help="files whose names to compare, instead of those of the C++ library")
    args = parser.parse_args()
    names = set()
    with tempfile.TemporaryDirectory() as tmp:
        files = args.files or [run("g++", f"-print-file-name=libstdc++.{end}").strip() for end in ("so", "a")]
        if not args.files:
            for compiler in ("g++", "clang++"):
                files.append(f"{tmp}/{compiler}.o")
                run(compiler, "-std=c++20", "-c", "-xc++", "-", "-o", files[-1], source=SOURCE)
        for file in files:
            for dynamic in ([], ["-D"]):
                rows = subprocess.run(["nm", "--format=posix", *dynamic, file], text=True, capture_output=True, check=True).stdout.splitlines()
                names |= {r.split()[0].split("@")[0] for r in rows if r.startswith("_Z")}
    names = sorted(names)
    text = "\n".join(names)
    expect, got = (subprocess.run(c, input=text, text=True, capture_output=True, check=True).stdout.splitlines()
                   for c in (["c++filt", "-i"], [args.demangle]))
    require(len(expect) == len(got) == len(names) > 1000, (len(names), len(got)))
    # An empty answer makes a link with such patterns fail.
    unread = sum(not g for g in got)
    wrong = [(n, e, g) for n, e, g in zip(names, expect, got) if g and e != g]
    require(not wrong, f"{len(wrong)} of {len(names)} names differ: {wrong[:5]}")
    require(1000*unread <= len(names), f"{unread} of {len(names)} names have no spelling")
    print(f"C++ spelling of {len(names)} names agrees with c++filt, and {unread} have none")


if __name__ == "__main__":
    main()
