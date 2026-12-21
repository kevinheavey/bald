"""Select, relocate and follow user-defined C++ exception classes across files."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import compare, execute
from link_reference_tools import at, rela_entries, require, run, symbol_name


TYPES = """
namespace demo {
struct Error { int code; };
struct Level : Error { int detail; };
struct Report : Level { int seq; };
}
extern __thread volatile int drops;
int probe(int);
"""

THROW = """
using namespace demo;
struct Guard { ~Guard() { drops += 3; } };
int probe(int n) {
#ifndef PLAIN
    Guard guard;
#endif
    if (n == 2) throw Error{7};
    if (n == 3) throw Level{{4}, 5};
    if (n == 4) throw Report{{{6}, 7}, 2};
    if (n == 5) throw 12;
    return 22;
}
"""

CATCH = """
__thread volatile int drops = 32;
int main(int argc, char**) {
    try { int result = probe(argc); return result + drops; }
    catch (const demo::Level& l) { return l.code + l.detail + drops; }
    catch (const demo::Error& e) { return e.code + drops; }
    catch (int n) { return n + drops; }
}
"""

NAMES = [b"N4demo5ErrorE", b"N4demo5LevelE", b"N4demo6ReportE"]
ROOT = b"_ZTVN10__cxxabiv117__class_type_infoE"
DERIVED = b"_ZTVN10__cxxabiv120__si_class_type_infoE"


def sym(data, sec, name, dynamic):
    off, size = sec[".dynsym" if dynamic else ".symtab"]
    idx, = [i for i in range(size//24) if symbol_name(data, sec, i, dynamic) == name]
    info, vis, section, value, size = struct.unpack_from("<BBHQQ", data, off+24*idx+4)
    require((info, vis) == (0x21, 0) and section != 0, ("not a weak definition", name))
    return idx, value, size


def inspect(ref, path, args, mutate):
    data = path.read_bytes()
    sec = sections(data)
    rels = {}
    for p, site, kind, idx, a in rela_entries(data, sec, ".rela.dyn"):
        require(site not in rels, "overlapping relocations")
        rels[site] = (kind, symbol_name(data, sec, idx, True), a)
        if mutate:
            damaged(ref, path, args, ".rela.dyn", p-sec[".rela.dyn"][0]+16, "uncaught exception")
    vtables = [symbol for kind, symbol, _ in rels.values() if kind == 1 and symbol.startswith(b"_ZTV")]
    require(sorted(vtables) == [ROOT, DERIVED, DERIVED], ("duplicate or missing vtables", vtables))
    decoded = run("readelf", "-Wr", path)
    require(all(name.decode()+"@CXXABI_1.3 " in decoded for name in (ROOT, DERIVED)), decoded)
    lsda, length = sec[".gcc_except_table"]
    # The loader seals the descriptor area after its relocations.
    phdr, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    relro = [struct.unpack_from("<Q16xQ", data, p+16)
             for p in range(phdr, phdr+56*count, 56) if struct.unpack_from("<I", data, p)[0] == 0x6474e552]
    require(bool(relro) == ("relro" in args), "wrong RELRO headers")
    start, extent = sec[".data.rel.ro"]
    if relro:
        (base, size), = relro
        require(base <= start and start+extent <= base+size, "unprotected class descriptors")
    parent = None
    for i, name in enumerate(NAMES):
        idx, desc, size = sym(data, sec, b"_ZTI"+name, True)
        _, text, n = sym(data, sec, b"_ZTS"+name, True)
        require(data[at(data, text):at(data, text)+n] == name+b"\0", "wrong class name bytes")
        require(start <= desc and desc+size <= start+extent, "misplaced descriptor")
        require(desc%8 == 0 and size == (16 if i == 0 else 24), "bad descriptor shape")
        require(rels[desc] == (1, ROOT if not i else DERIVED, 16), "wrong vtable address point")
        require(rels[desc+8] == (8, b"", text), "bad pointer to type name")
        if i:
            require(rels[desc+16] == (8, b"", parent), "base pointer differs from descriptor")
        parent = desc
        if i < 2:
            targets = [p+struct.unpack_from("<i", data, p)[0] for p in range(lsda, lsda+length-3, 4)]
            # Both hot and cold handler tables can name the same pointer.
            slots = {q for q in targets if rels.get(q) == (8, b"", desc)}
            require(len(slots) == 1, ("missing or split class handler", name, slots))
        if mutate:
            damaged(ref, path, args, ".dynsym", 24*idx+8, "uncaught exception")
            damaged(ref, path, args, ".rodata", at(data, text)-sec[".rodata"][0], "uncaught exception")


def malformed(ref):
    data = Path("gcc-from.o").read_bytes()
    sec = sections(data)
    prefix = ".data.rel.ro._ZTI"
    info = prefix+NAMES[0].decode()
    text = ".rodata._ZTS"+NAMES[0].decode()
    vptr = sec[".rela"+info][0]
    # The GCC copy of Error loses to the earlier Clang catcher's
    # descriptor. Its name, vptr and pointers still need checking.
    for off in [sec[info][0], sec[text][0], sec[text][0]+len(NAMES[0]),
                vptr, vptr+8, vptr+16, vptr+24, vptr+24+16]:
        broken = bytearray(data)
        broken[off] ^= 1
        Path("bad.o").write_bytes(broken)
        run(ref, "-o", "bad", *ARGS, "clang-to.o", "bad.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published malformed class")

    # All copies of Level must agree on its base. Report occurs
    # only in the thrower, so a self-edge instead tests termination.
    for i, reason in [(1, "inconsistent class definitions"), (2, "invalid class hierarchy")]:
        row = sec[".rela"+prefix+NAMES[i].decode()][0]+48
        idx, _, _ = sym(data, sec, b"_ZTI"+NAMES[i], False)
        broken = bytearray(data)
        struct.pack_into("<I", broken, row+12, idx)
        Path("bad.o").write_bytes(broken)
        run(ref, "-o", "bad", *ARGS, "clang-to.o", "bad.o", failure=reason)
        require(not Path("bad").exists(), "published invalid hierarchy")


def programs(ref, bald, clang):
    for label, cc in [("gcc", "g++"), ("clang", clang)]:
        for part, flags, src in [("from", [], THROW), ("plain", ["-DPLAIN"], THROW), ("to", [], CATCH)]:
            run(cc, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
                *flags, "-x", "c++", "-c", "-", "-o", f"{label}-{part}.o", source=TYPES+src)
    malformed(ref)
    for a in ["gcc", "clang"]:
        for b in ["gcc", "clang"]:
            for part in ["from", "plain"]:
                inputs = [a+"-"+part+".o", b+"-to.o"]
                if (part == "plain") == (a == b):
                    inputs.reverse()
                protection = "relro" if part == "from" else "norelro"
                args = ["-z", "lazy" if b == "gcc" else "now", "-z", protection, *ARGS, *inputs]
                out = Path(f"app-{a}-{b}-{part}")
                expected = [n-(3 if part == "plain" else 0) for n in [57, 42, 44, 48, 47]]
                compare(ref, bald, out, args, inputs, expected)
                inspect(ref, out, args, a != b and part == "from")
                packed = out.with_suffix(".packed")
                link(ref, packed, ["-z", "pack-relative-relocs", *args])
                require(".relr.dyn" in sections(packed.read_bytes()), "missing packed RTTI")
                execute(packed, expected)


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
        programs(ref, bald, args.clang)
    print("Lean C++ user types, single inheritance, shared descriptors and base catches passed")


if __name__ == "__main__":
    main()
