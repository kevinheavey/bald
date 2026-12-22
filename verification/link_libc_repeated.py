"""Compare ordinary, virtual and mixed repeated bases in C++ exception handlers."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_rtti import sym
from link_libc_throw import compare, execute
from link_libc_virtual import cross_dso
from link_reference_tools import at, require, run


TYPES = """
struct X { int value; };
struct A : X {};
struct S : X {};
struct B : A, S {};
struct C : virtual A, virtual S {};
struct D : virtual A, S {};
struct M : virtual X { int pad; };
struct L : M {};
struct R : M {};
struct J : L, R {};
struct K : S, M {};
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 5;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard g;
    if (n == 1) { B b; b.A::value = 36; b.S::value = 1; throw b; }
    if (n == 2) { C c; c.A::value = 2; c.S::value = 37; throw c; }
    if (n == 3) { D d; d.A::value = 38; d.S::value = 3; throw d; }
    if (n == 4) { J j; j.value = 39; throw j; }
    if (n == 5) { K k; k.S::value = 40; k.M::value = 4; throw k; }
    return 41;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        if (n == 4) {
            try { return raise_value(n); }
            catch (const M&) { return 1; }
        }
        int ret = raise_value(n);
        return count()+ret;
    } catch (const X &x) {
        return n == 4 ? count()+x.value : 2;
    } catch (const B &b) {
        return count()+b.A::value;
    } catch (const C &c) {
        return count()+c.S::value;
    } catch (const D &d) {
        return count()+d.A::value;
    } catch (const K &k) {
        return count()+k.S::value;
    } catch (...) {
        return 3;
    }
}
"""
EXPECTED = [42, 43, 44, 45, 46, 47]


def malformed(ref, inputs):
    def refuse(name, pos, value, why):
        objects = []
        for f in inputs:
            data = bytearray(Path(f).read_bytes())
            label = ".data.rel.ro."+name
            sec = sections(data)
            if label in sec:
                start = sec[label][0]+pos
                require(data[start] != value, ("unchanged", name, pos, value))
                data[start] = value
            out = Path("damaged-"+f)
            out.write_bytes(data)
            objects.append(out)
        run(ref, "-o", "invalid", *ARGS, *objects, failure=why)
        require(not Path("invalid").exists(), ("published damaged RTTI", name, pos, value))

    # Even consistent edits to every COMDAT copy must fail.
    for name, flags in [("B", 0), ("C", 2), ("D", 0), ("J", 1), ("J", 2), ("K", 3)]:
        refuse("_ZTI1"+name, 16, flags, "invalid class hierarchy")
    # B has no vtable. Its two X subobjects cannot have the same offset.
    refuse("_ZTI1B", 49, 0, "overlapping fixed base subobjects")
    # C has distinct virtual A and S objects, each with its own X.
    # J has two M objects but only a single X. K has a fixed X at
    # offset twelve and a virtual X at sixteen.
    for name, pos, value in [("C", 0, 8), ("J", 24, 16), ("K", 0, 12)]:
        refuse("_ZTV1"+name, pos, value, "inconsistent virtual base position")
    # The two construction tables for M belong to different subobjects.
    refuse("_ZTC1J16_1M", 0, 28, "invalid construction vtable displacement")


def inspect(ref, out, options):
    data = out.read_bytes()
    sec = sections(data)
    for name, flags in [(b"B", 1), (b"C", 1), (b"D", 1), (b"J", 3), (b"K", 1)]:
        _, address, _ = sym(data, sec, b"_ZTI1"+name, True)
        header = at(data, address+16)
        require(struct.unpack_from("<II", data, header) == (flags, 2), ("flags", name))
        bad = bytearray(data)
        bad[header] ^= 1
        Path("changed").write_bytes(bad)
        run(ref, "--compare-unwind", "changed", *options, failure="different runtime class descriptor")
    # K's primary dynamic base M is declared second and occupies offset zero.
    _, address, _ = sym(data, sec, b"_ZTI1K", True)
    header = at(data, address+16)
    require(struct.unpack_from("<q", data, header+16)[0] == 12*256+2, "misplaced fixed base")
    require(struct.unpack_from("<q", data, header+32)[0] == 2, "misplaced primary base")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        Path("native").mkdir()
        for opt in ["0", "2"]:
            for tag, cc in [("gcc", "g++"), ("clang", args.clang)]:
                for side, code in [("throw", THROW), ("catch", CATCH)]:
                    run(cc, "-std=c++17", "-O"+opt, "-fPIC", "-ffunction-sections",
                        "-fdata-sections", "-x", "c++", "-c", "-", "-o", f"{tag}-{side}.o",
                        source=TYPES+code)
            for a, b in [("gcc", "clang"), ("clang", "gcc")]:
                inputs = [f"{a}-throw.o", f"{b}-catch.o"]
                options = [*ARGS, "-z", "relro", *inputs]
                out = Path(f"repeated-{a}-{opt}")
                compare(ref, bald, out, options, inputs, EXPECTED)
                if opt == "0":
                    inspect(ref, out, options)
                    if a == "gcc":
                        malformed(ref, inputs)
                cross_dso(ref, bald, out, inputs, EXPECTED)
                packed = out.with_suffix(".packed")
                link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
                execute(packed, EXPECTED)
    print("Repeated subobjects, mixed virtual bases and unambiguous catches passed")


if __name__ == "__main__":
    main()
