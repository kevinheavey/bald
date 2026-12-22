"""Replay an ordered LSDA search and compare it with GCC and Clang catches."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import compare, execute
from link_reference_tools import require, run


TYPES = """
#include <stdexcept>
struct X {};
struct A : X {};
struct B : private X {};
struct C : A, B {};
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 30;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard guard;
    int *i = nullptr;
    char *p = nullptr;
    const char *q = nullptr;
    if (n == 1) throw X{};
    if (n == 2) throw A{};
    if (n == 3) throw B{};
    if (n == 4) throw C{};
    if (n == 5) throw i;
    if (n == 6) throw p;
    if (n == 7) throw q;
    if (n == 8) throw nullptr;
    if (n == 9) std::__throw_length_error("length");
    if (n == 10) std::__throw_range_error("range");
    if (n == 11) throw 11;
    if (n == 12) throw 12L;
    if (n == 13) throw static_cast<const int*>(i);
    return 19;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        int v = raise_value(n);
        return count()+v;
    }
    catch (const A&) { return count()+1; }
    catch (const X&) { return count()+2; }
    POINTERS
    catch (const void*) { return count()+5; }
    catch (const std::logic_error&) { return count()+6; }
    catch (const std::exception&) { return count()+7; }
    catch (int) { return count()+8; }
    catch (...) { return count()+9; }
}
"""
POINTERS = ["catch (const int*) { return count()+3; }", "catch (void*) { return count()+4; }"]
SOURCES = ["_ZTI"+name for name in ("1X", "1A", "1B", "1C", "Pi", "Pc", "PKc", "Dn",
                                   "St12length_error", "St11range_error", "i", "l", "PKi")]
HANDLERS = ["_ZTI"+name for name in ("1A", "1X", "PKi", "Pv", "PKv", "St11logic_error",
                                    "St9exception", "i")] + ["*"]

IMPORTS = """
#include <dlfcn.h>
#include <link.h>
#include <iostream>
#include <string>
#include <typeinfo>
#include <vector>
int main() {
    void *lib = dlopen("libstdc++.so.6", RTLD_NOW);
    if (!lib) return 1;
    std::vector<const std::type_info *> types;
    std::string name, version;
    size_t width;
    while (std::cin >> name >> version >> width) {
        void *p = dlvsym(lib, name.c_str(), version.c_str());
        Dl_info info;
        void *symbol = nullptr;
        if (!p || !dladdr1(p, &info, &symbol, RTLD_DL_SYMENT) || !symbol ||
            info.dli_saddr != p || !info.dli_sname || info.dli_sname != name ||
            static_cast<const ElfW(Sym) *>(symbol)->st_size != width) {
            std::cerr << name << "@" << version << " expected size " << width;
            return 2;
        }
        types.push_back(static_cast<const std::type_info *>(p));
    }
    for (auto src : types) {
        for (auto dst : types) {
            // The pointer case uses a null value. The standard exception
            // classes have only nonvirtual bases, so no object read is needed.
            void *object = nullptr;
            std::cout << dst->__do_catch(src, &object, 1);
        }
        std::cout << std::endl;
    }
}
"""


def check_imports(replay):
    rows = [line.split() for line in run(replay, "--imports").splitlines()]
    names = [name for name, _, _, _ in rows]
    require(len(names) == len(set(names)) and len(names) >= 95, names)
    requests = "".join(f"{name} {version} {width}\n" for name, version, width, _ in rows)
    run("g++", "-std=c++17", "-x", "c++", "-", "-ldl", "-o", "imports", source=IMPORTS)
    actual = run("./imports", source=requests).splitlines()
    for (src, _, _, bits), native in zip(rows, actual, strict=True):
        for dst, a, b in zip(names, bits, native, strict=True):
            require(a == b, (src, dst, a, b))


def inspect(result, expected):
    sites = {}
    for row in result.splitlines():
        frame, pc, size, source, kind, *fields = row.split()
        site = sites.setdefault((frame, pc, size), {})
        require(source not in site and int(size) > 0, row)
        site[source] = (kind, fields)
    kinds = set()
    typed = []
    for site in sites.values():
        require(list(site) == SOURCES, site)
        kinds.update(kind for kind, fields in site.values())
        if any(kind == "handler" and fields[-1] != "*" for kind, fields in site.values()):
            typed.append(site)
    # Only main's call into the thrower has a typed handler. Other
    # call sites can share a cleanup or a terminal catch-all record.
    require(len(typed) == 1 and kinds == {"handler", "cleanup", "propagate"}, (typed, kinds))
    selectors = {}
    pads = set()
    for source, target in zip(SOURCES, expected, strict=True):
        kind, fields = typed[0][source]
        require(kind == "handler" and len(fields) == 3, (source, kind, fields))
        pad, selector, name = fields
        require(name == HANDLERS[target-1] and int(pad) > 0, (source, name, target))
        require(selectors.setdefault(name, selector) == selector, (name, selector))
        pads.add(pad)
    require(len(pads) == 1 and sorted(map(int, selectors.values())) == list(range(1, 10)),
            (pads, selectors))


def exercise(ref, replay, bald, clang, opt, reverse):
    cc = ["g++", clang]
    if reverse:
        cc.reverse()
    pointers = POINTERS[::-1] if reverse else POINTERS
    first = 4 if reverse else 3
    expected = [2, 1, 9, 1, first, 4, 5, first, 6, 7, 8, 9, 3]
    statuses = [31+i for i in expected] + [50]
    objects = ["raise.o", "catch.o"]
    for compiler, obj, source in zip(cc, objects, [THROW, CATCH.replace("POINTERS", "\n".join(pointers))]):
        run(compiler, "-std=c++17", "-O"+opt, "-fPIC", "-ffunction-sections", "-fdata-sections",
            "-x", "c++", "-c", "-", "-o", obj, source=TYPES+source)
    out = Path(f"search-{opt}-{reverse}")
    args = [*ARGS, *objects]
    compare(ref, bald, out, args, objects, statuses)
    result = run(replay, out, *objects, "--search", *SOURCES)
    inspect(result, expected)
    run(replay, out, *objects, "--search", "_ZTI1Q", failure="incomplete action search")
    packed = out.with_suffix(".packed")
    link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *args])
    execute(packed, statuses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("replay", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    replay = args.replay.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        check_imports(replay)
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        for opt in ["0", "2"]:
            for reverse in [False, True]:
                exercise(ref, replay, bald, args.clang, opt, reverse)
    print("Checked ordered typed catches, catch-all and cleanup decisions in loaded LSDAs")


if __name__ == "__main__":
    main()
