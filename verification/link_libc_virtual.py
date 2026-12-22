"""Exercise Itanium virtual base adjustments, diamond catches and VTTs."""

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
from link_libc_unwind_compare import main_pc
from link_reference_tools import at, rela_entries, require, run


TYPES = """
struct X { int code; };
struct A : X { int tag; };
struct B : virtual A { int b; };
struct C : virtual A { int c; };
struct D : B, C { int d; };
struct Y { int y; };
struct E : virtual A, virtual Y { int e; };
struct F : virtual B, virtual C { int f; };
struct H : private virtual A {
    void set(int v) { code = v; }
    int read() const { return code; }
};
struct K : protected X {
    void set(int v) { code = v; }
    int read() const { return code; }
};
struct W : H, C {};
struct U { virtual int get() const { return u; } int u; };
struct V : virtual U { int v; };
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 5;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard g;
    if (n == 2) { B b; b.code = 36; throw b; }
    if (n == 3 || n == 4) { D d; d.code = 37; d.c = 38; throw d; }
    if (n == 5) { E e; e.y = 39; throw e; }
    if (n == 6) { F f; f.code = 40; throw f; }
    if (n == 7) { V v; v.u = 20; v.v = 21; throw v; }
    if (n == 8) { H h; h.set(41); throw h; }
    if (n == 9) { K k; k.set(42); throw k; }
    if (n == 10) { W w; w.C::code = 44; throw w; }
    return 13;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        if (n == 4) {
            try { raise_value(n); }
            catch (const C &c) { return count() + c.c; }
        }
        int ret = raise_value(n);
        return count() + ret;
    } catch (const Y &y) {
        return count() + y.y;
    } catch (const X &x) {
        return count() + x.code;
    } catch (const H &h) {
        return count() + h.read() + 1;
    } catch (const K &k) {
        return count() + k.read() + 1;
    } catch (const U &u) {
        auto p = dynamic_cast<const V*>(&u);
        return p ? count() + u.get() + p->v : 2;
    } catch (...) {
        return 3;
    }
}
"""
# H and K skip the X catch. W has a second, public path to the
# same A subobject and has to reach X before H.
EXPECTED = [19, 42, 43, 44, 45, 46, 47, 48, 49, 50]


def inspect(ref, out, options, compiler):
    data = out.read_bytes()
    sec = sections(data)
    rows = {p: (kind, value) for _, p, kind, _, value in rela_entries(data, sec, ".rela.dyn")}
    changed = []
    for name, width, offsets in [(b"B", 40, [-24]), (b"C", 40, [-24]),
                                 (b"D", 56, [0, 16]), (b"E", 56, [-24, -32])]:
        _, address, size = sym(data, sec, b"_ZTI1"+name, True)
        start = at(data, address)
        flags, count = struct.unpack_from("<II", data, start+16)
        expected = (2 if compiler == "gcc" else 3) if name == b"D" else 0
        require((size, flags, count) == (width, expected, len(offsets)), (name, size, flags, count))
        changed.append(start+16)
        for i, off in enumerate(offsets):
            pos = start+32+16*i
            word, = struct.unpack_from("<q", data, pos)
            require(word == off*256+(3 if off < 0 else 2), (name, off, word))
            changed.extend([pos, pos+1, pos+7])
    for name, flags in [(b"H", 1), (b"K", 0)]:
        _, address, size = sym(data, sec, b"_ZTI1"+name, True)
        start = at(data, address)
        header = struct.unpack_from("<II", data, start+16)
        require(size == 40 and header == (0, 1) and data[start+32] == flags,
                ("nonpublic base needs one VMI row", name, size, header))
        changed.append(start+32)
    _, info, _ = sym(data, sec, b"_ZTI1D", True)
    _, address, size = sym(data, sec, b"_ZTV1D", True)
    start = at(data, address)
    require(size == 48 and rows[address+16] == rows[address+40] == (8, info), "wrong RTTI pointers")
    first, top, _, second, back, _ = struct.unpack_from("<6q", data, start)
    require((first, top, second, back) == (32, 0, 16, -16), "incorrect diamond layout")
    require(first == second-back, "paths to shared base disagree")
    require("__dynamic_cast@CXXABI_1.3 " in run("readelf", "-Wr", out), "wrong cast ABI")
    changed.extend([start, start+8, start+24, start+32])
    for p in changed:
        buf = bytearray(data)
        buf[p] ^= 1
        Path("damaged").write_bytes(buf)
        run(ref, "--check", "damaged", *options, failure="uncaught exception")


def changed_tables(ref, path, options):
    data = path.read_bytes()
    sec = sections(data)
    slots = {p: (row+16, value) for row, p, kind, _, value in rela_entries(data, sec, ".rela.dyn")
             if kind == 8}

    def address(name):
        return sym(data, sec, name, False)[1]

    def refuse(pos, value, why="different runtime vtable"):
        changed = bytearray(data)
        struct.pack_into("<Q", changed, pos, value)
        Path("changed").write_bytes(changed)
        run(ref, "--compare-unwind", "changed", *options, failure=why)

    table = address(b"_ZTV1D")
    # Shift one arm of the diamond, then replace its class pointer by
    # another valid descriptor with the same vtable kind.
    refuse(at(data, table+24), 24)
    refuse(slots[table+40][0], address(b"_ZTI1B"))
    # Swap a VTT entry, change a construction offset, and redirect a
    # virtual method to a different function with a genuine frame.
    vtt = address(b"_ZTT1D")
    field, target = slots[vtt+8]
    refuse(field, slots[vtt+16][1])
    refuse(at(data, target-24), 24)
    method = address(b"_ZTV1V")+48
    refuse(slots[method][0], main_pc(data))
    # A class-layout change is detected independently of the tables.
    refuse(at(data, address(b"_ZTI1B")+32), (1 << 64)-32*256+3,
           "different runtime class descriptor")
    for name in [b"H", b"K"]:
        field = at(data, address(b"_ZTI1"+name)+32)
        word = struct.unpack_from("<Q", data, field)[0]
        refuse(field, word ^ 2, "different runtime class descriptor")


def malformed(ref):
    data = Path("gcc-0-throw.o").read_bytes()
    sec = sections(data)
    b = sec[".data.rel.ro._ZTI1B"][0]
    d = sec[".data.rel.ro._ZTI1D"][0]
    h = sec[".data.rel.ro._ZTI1H"][0]
    table = sec[".data.rel.ro._ZTV1D"][0]
    vtt = sec[".rela.data.rel.ro._ZTT1D"][0]
    build = sec[".data.rel.ro._ZTC1D16_1C"][0]
    # Fixed positive displacement tagged as virtual, reserved bit, bad
    # alignment, slot in the header and slot before the address point.
    changes = [(b+32, 8, off*256+3) for off in [24, -25, -16, -32]]
    # A public edge in H is well-formed in isolation but conflicts
    # with the catcher's private definition. Both copies must agree.
    changes += [(h+32, 1, 3), (b+32, 1, 5), (b+16, 4, 2), (d+16, 4, 0), (d+16, 4, 1),
                (table+24, 8, 24), (table+32, 8, -8), (vtt+16, 8, 16),
                (vtt+8, 4, 2), (build, 8, 32)]
    for pos, width, value in changes:
        buf = bytearray(data)
        buf[pos:pos+width] = value.to_bytes(width, "little", signed=True)
        Path("bad.o").write_bytes(buf)
        run(ref, "-o", "invalid", *ARGS, "bad.o", "clang-0-catch.o", failure="uncaught exception")
        require(not Path("invalid").exists(), ("published malformed vtable", pos, value))


def cross_dso(ref, bald, out, inputs, expected):
    # The shared thrower has private TLS, a C++ personality
    # and weak RTTI and vtable objects in one dependency.
    lib = out.with_suffix(".so")
    shared = ["-shared", "-soname", lib, inputs[0]]
    link(ref, lib, shared)
    client = out.with_suffix(".client")
    opts = ["-rpath", "$ORIGIN", *ARGS, inputs[1], "--as-needed", lib]
    link(ref, client, opts)
    execute(client, expected)
    native = Path("native") / lib
    for i, driver in enumerate(["-fuse-ld=bfd"] + (["-B./bin/"] if bald else [])):
        run("g++", driver, "-shared", "-Wl,-soname,"+lib.name, "-o", native, inputs[0])
        run(ref, "--compare-unwind", native, *shared)
        run("g++", driver, "-pie", "-Wl,-rpath,$ORIGIN/native",
            "-o", "control", inputs[1], native)
        execute(Path("control"), expected)
        run(ref, "--compare-unwind", "control", *opts, "--against", native)
        local = native.with_suffix(f".client-{i}")
        link(ref, local, [*opts[:-1], native])
        execute(local, expected)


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
        for label, cc in [("gcc", "g++"), ("clang", args.clang)]:
            for side, code in [("throw", THROW), ("catch", CATCH)]:
                for opt in ["0", "2"]:
                    run(cc, "-std=c++17", "-O"+opt, "-fPIC", "-ffunction-sections",
                        "-fdata-sections", "-x", "c++", "-c", "-", "-o", f"{label}-{opt}-{side}.o",
                        source=TYPES+code)
        Path("native").mkdir()
        malformed(ref)
        for a, b in [("gcc", "clang"), ("clang", "gcc")]:
            for opt in ["0", "2"]:
                inputs = [f"{a}-{opt}-throw.o", f"{b}-{opt}-catch.o"]
                options = [*ARGS, "-z", "relro", *inputs]
                out = Path(f"virtual-{a}-{opt}")
                compare(ref, bald, out, options, inputs, EXPECTED)
                if opt == "0":
                    inspect(ref, out, options, a)
                    if a == "gcc":
                        run(ref, "--compare-unwind", out, *options)
                        changed_tables(ref, Path("other"), options)
                cross_dso(ref, bald, out, inputs, EXPECTED)
                packed = out.with_suffix(".packed")
                link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
                execute(packed, EXPECTED)
    print("Public and nonpublic bases, shared diamonds and polymorphic adjustments passed")


if __name__ == "__main__":
    main()
