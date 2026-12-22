"""Keep template arguments distinct in C++ exception types and construction vtables."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic import sections
from link_dynamic_exceptions import compile_cpp
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_rtti import sym
from link_libc_throw import compare, execute
from link_libc_virtual import cross_dso
from link_reference_tools import at, require, run


TYPES = """
namespace runtime {
struct Tag {};
template <typename T, int Id> struct Payload { int value; };
template <typename T> struct Left : virtual T { int l; };
template <typename T> struct Right : virtual T { int r; };
template <typename T> struct Problem : Left<T>, Right<T> {};
template <typename T, typename U, bool B> struct Pair { int value; };
using Base = Payload<Tag, 42>;
using Next = Payload<Tag, 43>;
using Other = Payload<Tag, -1>;
using Repeat = Pair<Tag, Tag, true>;
using Special = Pair<Payload<int, 1>, Payload<long, 2>, true>;
using Pointers = Pair<const Tag *, const Tag *, false>;
}
using namespace runtime;
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 1;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard g;
    if (n == 2) { Problem<Base> o; o.value = 40; throw o; }
    if (n == 3) throw Next{40};
    if (n == 4) throw Other{40};
    if (n == 5) throw Repeat{40};
    if (n == 6) throw Pointers{40};
    if (n == 7) throw Special{40};
    return 10;
}
"""
CATCH = """
int main(int n, char**) {
    try { int i = raise_value(n); return count() + i; }
    catch (const Other &e) { return count() + e.value + 2; }
    catch (const Next &e) { return count() + e.value + 1; }
    catch (const Base &e) { return count() + e.value; }
    catch (const Repeat &e) { return count() + e.value + 3; }
    catch (const Pointers &e) { return count() + e.value + 4; }
    catch (const Special &e) { return count() + e.value + 5; }
}
"""
EXPECTED = [12, 42, 43, 44, 45, 46, 47]
BASE = b"N7runtime7PayloadINS_3TagELi42EEE"


def malformed(ref):
    data = Path("gcc-throw.o").read_bytes()
    # Replace every copy, including the section and group names. A
    # substitution for a different, existing type is just as invalid
    # in this construction vtable as an out-of-range substitution.
    for original, edited in [
        (b"NS_4LeftIS3_EE", b"NS_4LeftIS2_EE"),
        (b"NS_4LeftIS3_EE", b"NS_4LeftISZ_EE"),
        (b"NS_3TagE", b"NS_4TagE"),
        (b"Li42E", b"Li02E"),
        (b"Lin1E", b"Ljn1E"),
        (b"Lb1E", b"Lb2E"),
        (b"S1_Lb1", b"S9_Lb1"),
        (b"NS1_Il", b"NS2_Il"),
    ]:
        require(original in data and len(edited) == len(original), original)
        Path("bad.o").write_bytes(data.replace(original, edited))
        reason = "invalid construction vtable name" if b"Left" in original else "invalid class descriptor"
        run(ref, "-o", "bad", *ARGS, "bad.o", "clang-catch.o", failure=reason)
        require(not Path("bad").exists(), ("published malformed template", edited))


def names(ref, out, options, local):
    data = out.read_bytes()
    sec = sections(data)
    _, ptr, n = sym(data, sec, b"_ZTS"+BASE, local)
    pos = at(data, ptr)
    require(data[pos:pos+n] == BASE+b"\0", "wrong class name bytes")
    for i in (BASE.index(b"42")+1, len(BASE)):
        changed = bytearray(data)
        changed[pos+i] ^= 1
        Path("changed").write_bytes(changed)
        if local:
            run(ref, "--check", "changed", *options, failure="changed ELF field or payload")
        run(ref, "--compare-unwind", "changed", *options,
            failure="missing or ambiguous runtime class descriptor")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        Path("native").mkdir()
        for label, cc in [("gcc", "g++"), ("clang", args.clang)]:
            for side, code in [("throw", THROW), ("catch", CATCH)]:
                compile_cpp(cc, f"{label}-{side}.o", TYPES+code, "-fPIC", "-ffunction-sections",
                            "-fdata-sections")
        malformed(ref)
        for a, b in [("gcc", "clang"), ("clang", "gcc")]:
            inputs = [f"{a}-throw.o", f"{b}-catch.o"]
            out = Path(a+"-templates")
            options = [*ARGS, *inputs]
            compare(ref, bald, out, options, inputs, EXPECTED)
            run(ref, "--compare-unwind", out, *options)
            names(ref, out, options, True)
            names(ref, Path("other"), options, False)
            cross_dso(ref, bald, out, inputs, EXPECTED)
            packed = out.with_suffix(".packed")
            link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
            execute(packed, EXPECTED)
    print("Template exception identities, virtual diamond, substitution and TLS cleanup passed")


if __name__ == "__main__":
    main()
