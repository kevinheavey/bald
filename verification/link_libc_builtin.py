"""Check versioned libstdc++ fundamental, pointer and nullptr exception types."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import compare, execute
from link_libc_virtual import cross_dso
from link_reference_tools import rela_entries, require, run, symbol_name


TYPES = """
extern "C" int raise_value(int);
extern "C" int count();
"""
THROW = """
static __thread volatile int drops = 30;
struct Guard { ~Guard() { ++drops; } };
extern "C" int count() { return drops; }
extern "C" int raise_value(int n) {
    Guard guard;
    static int value = 11;
    static char16_t wide = 12;
    if (n == 1) throw &value;
    if (n == 2) throw &wide;
    if (n == 3) throw nullptr;
    if (n == 4) throw char32_t(14);
    if (n == 5) throw char8_t(15);
    if (n == 6) throw static_cast<__int128>(16);
    if (n == 7) throw static_cast<unsigned __int128>(17);
    if (n == 8) throw static_cast<void*>(&value);
    if (n == 9) throw char16_t(19);
    return 20;
}
"""
CATCH = """
int main(int n, char**) {
    try {
        int v = raise_value(n);
        return v+count();
    } catch (const int* p) {
        return count()+(p ? *p : 13);
    } catch (const char16_t* p) {
        return count()+*p;
    } catch (char32_t v) {
        return count()+v;
    } catch (char8_t v) {
        return count()+v;
    } catch (__int128 v) {
        return count()+int(v);
    } catch (unsigned __int128 v) {
        return count()+int(v);
    } catch (const void* p) {
        return p ? count()+18 : 1;
    } catch (char16_t v) {
        return count()+v;
    } catch (...) {
        return 2;
    }
}
"""
EXPECTED = list(range(42, 52))
VERSIONS = {"Pi": "1.3", "PKi": "1.3", "Pv": "1.3", "PKv": "1.3",
            "PDs": "1.3.3", "PKDs": "1.3.3", "Di": "1.3.3", "Ds": "1.3.3",
            "Dn": "1.3.5", "n": "1.3.5", "o": "1.3.5", "Du": "1.3.12"}


def build(tag, cc, model):
    inputs = []
    for side, code in [("throw", THROW), ("catch", CATCH)]:
        name = f"{tag}-{side}.o"
        run(cc, "-std=c++20", "-O2", model, "-ffunction-sections", "-fdata-sections",
            "-x", "c++", "-c", "-", "-o", name, source=TYPES+code)
        inputs.append(name)
    return inputs


def inspect(ref, out, options):
    data = out.read_bytes()
    sec = sections(data)
    relocs = run("readelf", "-Wr", out)
    slots = {}
    for row, _, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True).decode()
        if not name.startswith("_ZTI"):
            continue
        key = name[4:]
        require(name+"@CXXABI_"+VERSIONS[key]+" " in relocs, ("wrong ABI version", name))
        require(kind in [1, 6] and addend == 0, ("bad RTTI request", name, kind, addend))
        slots[key, kind] = row, idx
    require({key for key, _ in slots} == VERSIONS.keys(), slots)
    if out.name == "gcc-pie":
        # A pointer to const is a separate type, even though the
        # personality may allow the qualification conversion.
        for old, new in [(("PKi", 1), ("Pi", 6)), (("PDs", 6), ("PKDs", 1)),
                         (("Dn", 6), ("n", 1))]:
            bad = bytearray(data)
            struct.pack_into("<I", bad, slots[old][0]+12, slots[new][1])
            Path("changed").write_bytes(bad)
            run(ref, "--compare-unwind", "changed", *options, failure="uncaught exception")
        bad = bytearray(data)
        base = sec[".gnu.version"][0]
        dst = base+2*slots["Du", 1][1]
        src = base+2*slots["Di", 1][1]
        require(bad[dst:dst+2] != bad[src:src+2], "expected distinct version indices")
        bad[dst:dst+2] = bad[src:src+2]
        Path("changed").write_bytes(bad)
        run(ref, "--compare-unwind", "changed", *options, failure="uncaught exception")


def copies(ref, inputs, options):
    run("g++", "-pie", "-fuse-ld=bfd", "-o", "copies", *inputs)
    data = Path("copies").read_bytes()
    sec = sections(data)
    found = {symbol_name(data, sec, idx, True): idx
             for _, _, kind, idx, _ in rela_entries(data, sec, ".rela.dyn") if kind == 5}
    for name, width in [(b"_ZTIPi", 32), (b"_ZTIPDs", 32), (b"_ZTIDn", 16)]:
        require(name in found, ("missing imported RTTI copy", name))
        field = sec[".dynsym"][0]+24*found[name]+16
        require(struct.unpack_from("<Q", data, field)[0] == width, ("wrong copy size", name))
        bad = bytearray(data)
        struct.pack_into("<Q", bad, field, 16 if width == 32 else 32)
        Path("changed").write_bytes(bad)
        run(ref, "--compare-unwind", "changed", *options, failure="uncaught exception")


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
        gcc = build("gcc", "g++", "-fPIC")
        clang = build("clang", args.clang, "-fPIC")
        pie = build("pie", "g++", "-fPIE")
        for tag, inputs in [("gcc-pie", pie), ("gcc", [gcc[0], clang[1]]),
                            ("clang", [clang[0], gcc[1]])]:
            out = Path(tag)
            options = [*ARGS, *inputs]
            compare(ref, bald, out, options, inputs, EXPECTED)
            inspect(ref, out, options)
            packed = out.with_suffix(".packed")
            link(ref, packed, ["--gc-sections", "-z", "pack-relative-relocs", *options])
            execute(packed, EXPECTED)
            if tag == "gcc-pie":
                copies(ref, inputs, options)
            else:
                cross_dso(ref, bald, out, inputs, EXPECTED)
    print("Versioned scalar, pointer, qualification and nullptr catches passed")


if __name__ == "__main__":
    main()
