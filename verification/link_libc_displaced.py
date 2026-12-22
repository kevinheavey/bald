"""Catch a non-polymorphic base displaced by a derived class's own vptr."""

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
struct X { int code; };
struct Y { int tag; };
struct A : X { virtual int read() const { return code; } };
struct B : X, Y { virtual int read() const { return tag; } };
struct C : private X {
    void set(int v) { code = v; }
    virtual int read() const { return code; }
};
struct D : X { virtual ~D() {} };
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 10;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard g;
    if (n == 1) { A a; a.code = 31; throw a; }
    if (n == 2) { B b; b.code = 1; b.tag = 32; throw b; }
    if (n == 3) { C c; c.set(33); throw c; }
    if (n == 4) { D d; d.code = 34; throw d; }
    return 35;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        int v = raise_value(n);
        return count()+v;
    } catch (const Y &y) {
        return count()+y.tag;
    } catch (const X &x) {
        return n == 3 ? 1 : count()+x.code;
    } catch (const C &c) {
        return count()+c.read();
    } catch (...) {
        return 2;
    }
}
"""
EXPECTED = [42, 43, 44, 45, 46]


def inspect(ref, out, options, sized):
    data = out.read_bytes()
    sec = sections(data)
    relocs = run("readelf", "-Wr", out)
    delete = "_ZdlPvm@CXXABI_1.3.9" if sized else "_ZdlPv@GLIBCXX_3.4"
    require(delete+" " in relocs, ("wrong deleting destructor import", delete))
    for name, words in [(b"A", [2050]), (b"B", [2050, 3074]), (b"C", [2048]), (b"D", [2050])]:
        _, addr, size = sym(data, sec, b"_ZTI1"+name, True)
        start = at(data, addr)
        require(size == 24+16*len(words) and
                struct.unpack_from("<II", data, start+16) == (0, len(words)), ("bad VMI", name))
        for i, expected in enumerate(words):
            field = start+32+16*i
            require(struct.unpack_from("<Q", data, field)[0] == expected, ("wrong base row", name))
            changed = bytearray(data)
            changed[field+1] = 0
            Path("bad").write_bytes(changed)
            run(ref, "--compare-unwind", "bad", *options, failure="different runtime class descriptor")


def malformed(ref, inputs):
    data = Path(inputs[0]).read_bytes()
    sec = sections(data)
    for name, offset in [("A", 0), ("A", 4), ("B", 7), ("D", 1)]:
        field = sec[".data.rel.ro._ZTI1"+name][0]+33
        changed = bytearray(data)
        changed[field] = offset
        Path("damaged.o").write_bytes(changed)
        run(ref, "-o", "invalid", *ARGS, "damaged.o", inputs[1], failure="unsupported base offsets")
        require(not Path("invalid").exists(), ("published invalid base", name, offset))


def duplicate(ref, bald, inputs):
    # Both GCC objects define D1 and D2 at one location, plus a
    # separate D0 text section with its own relocation table and FDE.
    run("g++", "-std=c++17", "-O2", "-fPIC", "-fsized-deallocation",
        "-ffunction-sections", "-fdata-sections", "-x", "c++", "-c", "-",
        "-o", "extra.o", source=TYPES+"void another_throw() { throw D{}; }")
    for i, pair in enumerate([[inputs[0], "extra.o"], ["extra.o", inputs[0]]]):
        objects = pair+[inputs[1]]
        compare(ref, bald, Path(f"pair-{i}"), [*ARGS, *objects], objects, EXPECTED)
    data = Path("extra.o").read_bytes()
    start, size = sections(data)[".strtab"]
    for name in [b"_ZN1DD5Ev", b"_ZN1DD0Ev", b"_ZN1DD1Ev"]:
        pos = data.index(name+b"\0", start, start+size)
        damaged = bytearray(data)
        damaged[pos+4] = ord("Q")
        Path("wrong.o").write_bytes(damaged)
        run(ref, "-o", "invalid", *ARGS, *inputs, "wrong.o",
            failure="invalid deleting destructor group")
        require(not Path("invalid").exists(), ("published mismatched destructor", name))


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
        for tag, cc, flag in [("gcc", "g++", "-fsized-deallocation"),
                              ("clang", args.clang, "-fno-sized-deallocation")]:
            for side, code in [("throw", THROW), ("catch", CATCH)]:
                run(cc, "-std=c++17", "-O2", "-fPIC", flag, "-ffunction-sections",
                    "-fdata-sections", "-x", "c++", "-c", "-", "-o", f"{tag}-{side}.o",
                    source=TYPES+code)
        for a, b in [("gcc", "clang"), ("clang", "gcc")]:
            inputs = [a+"-throw.o", b+"-catch.o"]
            options = [*ARGS, "-z", "relro", *inputs]
            out = Path("displaced-"+a)
            compare(ref, bald, out, options, inputs, EXPECTED)
            inspect(ref, out, options, a == "gcc")
            malformed(ref, inputs)
            if a == "gcc":
                duplicate(ref, bald, inputs)
            cross_dso(ref, bald, out, inputs, EXPECTED)
            packed = out.with_suffix(".packed")
            link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
            execute(packed, EXPECTED)
    print("Displaced public and private bases and virtual deleting destructors passed")


if __name__ == "__main__":
    main()
