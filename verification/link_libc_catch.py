"""Compare Lean class conversions with C++ catch selection and TLS cleanup."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import compare, execute
from link_libc_virtual import cross_dso
from link_reference_tools import require, run


TYPES = """
struct X { int n; };
struct A : X {};
struct B : private X {};
struct C : A, B {};
struct D : private virtual X {};
struct E : virtual X {};
struct F : D, E {};
struct G : E, D {};
struct H : protected A {};
struct J : A, D {};
struct K : B, E {};
struct L : D, private E {};
struct M : virtual A {};
struct N : private virtual A {};
struct O : N, M {};
struct Z {};
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 40;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard guard;
#ifdef SHARED_THROWER
    if (n == 1) throw C{};
    if (n == 2) { F f; f.n = 7; throw f; }
    if (n == 3) throw L{};
#else
    if (n == 1) throw X{1};
    if (n == 2) throw A{{2}};
    if (n == 3) throw B{};
    if (n == 4) throw C{};
    if (n == 5) throw D{};
    if (n == 6) { E e; e.n = 6; throw e; }
    if (n == 7) { F f; f.n = 7; throw f; }
    if (n == 8) { G g; g.n = 8; throw g; }
    if (n == 9) throw H{};
    if (n == 10) throw J{};
    if (n == 11) throw K{};
    if (n == 12) throw L{};
    if (n == 13) { O o; o.M::n = 13; throw o; }
    if (n == 14) throw Z{};
#endif
    return 15;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        int v = raise_value(n);
        return count()+v;
    } catch (const X &x) {
        return count()+x.n;
    } catch (...) {
        return count()+20;
    }
}
"""
# A second, inaccessible copy blocks C, J and K. For F, G and O
# the inaccessible path reaches the very same object. L has no
# public path. Z has no X at all.
TAGS = "XABCDEFGHJKLOZ"
MATCHES = {"X": 1, "A": 2, "E": 6, "F": 7, "G": 8, "O": 13}
EXPECTED = [41+MATCHES.get(tag, 20) for tag in TAGS] + [56]


def build(opt, clang):
    for tag, cc in [("gcc", "g++"), ("clang", clang)]:
        for side, code in [("throw", THROW), ("catch", CATCH)]:
            run(cc, "-std=c++17", "-O"+opt, "-fPIC", "-ffunction-sections",
                "-fdata-sections", "-x", "c++", "-c", "-", "-o", f"{tag}-{opt}-{side}.o",
                source=TYPES+code)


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
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        Path("native").mkdir()
        for opt in ["0", "2"]:
            build(opt, args.clang)
            for a, b in [("gcc", "clang"), ("clang", "gcc")]:
                inputs = [f"{a}-{opt}-throw.o", f"{b}-{opt}-catch.o"]
                options = [*ARGS, *inputs]
                out = Path(f"catch-{a}-{opt}")
                compare(ref, bald, out, options, inputs, EXPECTED)
                result = run(replay, out, *inputs, "_ZTI1X", *("_ZTI1"+tag for tag in TAGS))
                require(result.splitlines() == ["match" if tag in MATCHES else "skip" for tag in TAGS],
                        ("wrong class conversions", a, opt, result))
                run(replay, out, *inputs, "_ZTI1X", "_ZTI1Q", failure="incomplete class graph")
                run(replay, out, *inputs, "_ZTI1A", "_ZTI1C", failure="missing typed handler")
                packed = out.with_suffix(".packed")
                link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
                execute(packed, EXPECTED)
                if opt == "2":
                    # Cover two copies, a shared public copy and an
                    # inaccessible diamond with the thrower in a DSO.
                    cc = "g++" if a == "gcc" else args.clang
                    run(cc, "-std=c++17", "-O2", "-fPIC", "-ffunction-sections",
                        "-fdata-sections", "-DSHARED_THROWER", "-x", "c++", "-c", "-",
                        "-o", "shared.o", source=TYPES+THROW)
                    cross_dso(ref, bald, out, ["shared.o", inputs[1]], [61, 48, 61, 56])
    print("Checked public, private, ambiguous and shared class conversions against C++ handlers")


if __name__ == "__main__":
    main()
