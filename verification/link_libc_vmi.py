"""Cross a C++ multiple-inheritance hierarchy during exception unwinding."""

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
from link_reference_tools import at, rela_entries, require, run, symbol_name


TYPES = """
namespace demo {
struct Prefix { long value; };
struct Detail { int code; };
struct Tag { int tag; };
struct Message : Prefix, Detail { int last; };
struct Report : Tag, Message { long seq; };
struct Triple : Prefix, Detail, Tag {};
}
extern __thread volatile int drops;
int probe(int);
using namespace demo;
"""
THROW = """
struct Guard { ~Guard() { drops += 3; } };
int probe(int n) {
    Guard guard;
    if (n == 2) throw Message{{51}, {7}, 19};
    if (n == 3 || n == 4) throw Report{{21}, {{33}, {9}, 14}, 27};
    if (n == 5 || n == 6) throw Triple{{11}, {15}, {13}};
    return 22;
}
"""
CATCH = """
__thread volatile int drops = 32;
int main(int argc, char**) {
    try {
        if (argc == 4 || argc == 5) {
            try { probe(argc); }
            catch (const Report &r) { return drops + r.seq; }
            catch (const Tag &t) { return drops + t.tag; }
            return 1;
        }
        int v = probe(argc);
        return drops + v;
    } catch (const Detail &d) {
        return drops + d.code;
    } catch (...) {
        return 2;
    }
}
"""
VMI = b"_ZTVN10__cxxabiv121__vmi_class_type_infoE"
EDGES = {
    "Message": [("Prefix", 0), ("Detail", 8)],
    "Report": [("Tag", 0), ("Message", 8)],
    "Triple": [("Prefix", 0), ("Detail", 8), ("Tag", 12)],
}


def descriptor(name):
    return f"_ZTIN4demo{len(name)}{name}E"


def inspect(ref, out, opts, mutate):
    data = out.read_bytes()
    sec = sections(data)
    rows = {p: (q, kind, symbol_name(data, sec, idx, True), a)
            for q, p, kind, idx, a in rela_entries(data, sec, ".rela.dyn")}
    require(VMI.decode()+"@CXXABI_1.3 " in run("readelf", "-Wr", out), "missing VMI version")
    changes = []
    for name, edges in EDGES.items():
        idx, addr, size = sym(data, sec, descriptor(name).encode(), True)
        here = at(data, addr)
        require(size == 24+16*len(edges) and rows[addr][1:] == (1, VMI, 16), ("bad descriptor", name))
        require(struct.unpack_from("<II", data, here+16) == (0, len(edges)), ("bad VMI flags", name))
        changes.extend([here+16, here+20, sec[".dynsym"][0]+24*idx+16])
        for i, (base, off) in enumerate(edges):
            _, target, _ = sym(data, sec, descriptor(base).encode(), True)
            pos = 24+16*i
            row, kind, _, value = rows[addr+pos]
            flags, = struct.unpack_from("<Q", data, here+pos+8)
            require((kind, value, flags) == (8, target, off*256+2) and addr+pos+8 not in rows,
                    ("wrong base pointer or adjustment", name, base))
            changes.extend([row, row+16, here+pos+8, here+pos+9])
    if mutate:
        for p in changes:
            bad = bytearray(data)
            bad[p] ^= 1
            Path("changed").write_bytes(bad)
            run(ref, "--check", "changed", *opts, failure="uncaught exception")


def malformed(ref):
    data = Path("gcc-from.o").read_bytes()
    sec = sections(data)
    label = ".data.rel.ro."+descriptor("Message")
    obj = sec[label][0]
    row = sec[".rela"+label][0]+48
    # A later copy loses COMDAT selection but must still be well formed
    # and agree with the winning copy on its base subobject offsets.
    for pos, value in [(obj+16, 1), (obj+20, 3), (obj+24, 1), (obj+32, 3),
                       (obj+32, 0), (obj+33, 4), (obj+49, 7), (obj+55, 128),
                       (row, 16), (row+8, 2), (row+16, 8)]:
        bad = bytearray(data)
        bad[pos] = value
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "invalid", *ARGS, "clang-to.o", "bad.o", failure="uncaught exception")
        require(not Path("invalid").exists(), "published invalid VMI descriptor")

    # Report already has a Detail subobject through Message. Making
    # Detail a direct base as well would require different hierarchy
    # flags. Pointing to Report itself would create a cycle.
    for target in ["Detail", "Report"]:
        for name in ["gcc-from.o", "clang-to.o"]:
            buf = bytearray(Path(name).read_bytes())
            sec = sections(buf)
            row = sec[".rela.data.rel.ro."+descriptor("Report")][0]+48
            idx, _, _ = sym(buf, sec, descriptor(target).encode(), False)
            struct.pack_into("<I", buf, row+12, idx)
            Path("bad-"+name).write_bytes(buf)
        run(ref, "-o", "invalid", *ARGS, "bad-gcc-from.o", "bad-clang-to.o", failure="invalid class hierarchy")
        require(not Path("invalid").exists(), "published repeated or cyclic base")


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
            for part, source in [("from", THROW), ("to", CATCH)]:
                run(cc, "-std=c++17", "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections",
                    "-x", "c++", "-c", "-", "-o", f"{label}-{part}.o", source=TYPES+source)
        malformed(ref)
        # Detail in Report is 8 + 8 bytes from the start, and Tag in
        # Triple is at offset 12. Every return also counts the TLS cleanup.
        expected = [57, 42, 44, 62, 48, 50]
        for a in ["gcc", "clang"]:
            for b in ["gcc", "clang"]:
                inputs = [a+"-from.o", b+"-to.o"]
                if a != b:
                    inputs.reverse()
                options = ["-z", "now" if a == b else "lazy", "-z", "relro", *ARGS, *inputs]
                out = Path(f"vmi-{a}-{b}")
                compare(ref, bald, out, options, inputs, expected)
                inspect(ref, out, options, a == "gcc" and b == "clang")
                packed = out.with_suffix(".packed")
                link(ref, packed, ["-z", "pack-relative-relocs", *options])
                execute(packed, expected)
    print("Two, three and nested public bases passed C++ exception, TLS cleanup and RTTI checks")


if __name__ == "__main__":
    main()
