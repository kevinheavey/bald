"""Catch and rethrow across C and C++ objects sharing one executable's TLS."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc_throw import changed_input
from link_libc_types import exercise
from link_reference_tools import (
    at, compare_file, compare_linked, hosted, refuse_flips, rela_entries, require, run, symbol_name,
    unwind_linked,
)


DRIVER = """
#include <new>
#include <stdexcept>
extern int finish(int);
__thread volatile int clean = 30;
static int ready;
__attribute__((constructor)) static void init() { ready = 1; }
int main(int argc, char**) {
    if (!ready) return 1;
    try {
        int r = finish(argc);
        return r + clean;
    } catch (const std::bad_alloc&) {
        return clean == 40 ? 44 : 1;
    } catch (const std::exception&) {
        return clean == 38 ? 42 : 2;
    }
}
"""

MIDDLE = """
#include <new>
extern __thread volatile int clean;
extern "C" int relay(int);
struct Guard { ~Guard() { clean += 3; } };
int finish(int n) {
    Guard g;
    try {
        return relay(n);
    } catch (const std::bad_alloc&) {
        clean += 2;
        throw;
    }
}
"""

RELAY = """
extern int raise_test(int);
int relay(int n) { return raise_test(n)+1; }
"""

THROWER = """
#include <new>
#include <stdexcept>
extern __thread volatile int clean;
struct Drop { ~Drop() { clean += 5; } };
extern "C" int raise_test(int n) {
    Drop drop;
    if (n == 1) return 18;
    if (n == 2) std::__throw_bad_alloc();
    std::__throw_out_of_range_fmt("too many %d", n);
}
"""


def inspect(ref, path, args, objects):
    data = path.read_bytes()
    sec = sections(data)
    unwind_linked(ref, path)
    expected = [b"__gxx_personality_v0", b"_ZTISt9bad_alloc", b"_ZTISt9exception"]
    typed = [(p, site, symbol_name(data, sec, idx, True)) for p, site, kind, idx, _
             in rela_entries(data, sec, ".rela.dyn") if kind == 1]
    require(sorted(row[2] for row in typed) == sorted(expected), ("wrong shared slots", typed))
    require(len({site for _, site, _ in typed}) == 3, "aliased type or personality pointer")
    # Follow all positive filters for bad_alloc through the output
    # displacement. Include any copies in a cold partition.
    slot, = [site for _, site, symbol in typed if symbol == expected[1]]
    count = 0
    for obj in objects:
        src = Path(obj).read_bytes()
        table = sections(src)
        for name in table:
            if name.startswith(".rela.gcc_except_table"):
                for _, _, _, idx, _ in rela_entries(src, table, name):
                    count += symbol_name(src, table, idx, False) == b"DW.ref."+expected[1]
    start, size = sec[".gcc_except_table"]
    pos = [p for p in range(start, start+size-3, 4)
           if p+struct.unpack_from("<i", data, p)[0] == slot]
    require(len(pos) == count and count >= 2, ("missing shared handlers", pos, count))
    init, length = sec[".init_array"]
    callbacks = [p for p, site, kind, _, _ in rela_entries(data, sec, ".rela.dyn")
                 if kind == 8 and init <= at(data, site) < init+length]
    require(len(callbacks) == length//8 == 2, ("missing constructor", callbacks))
    refuse_flips(ref, path, args, [*pos, *(p+12 for p, _, _ in typed), *(p+16 for p in callbacks),
                                   sec[".eh_frame_hdr"][0]])


def invalid(ref):
    # The first copy of a slot counts. Another one can be broken.
    data = bytearray(Path("middle.o").read_bytes())
    slot = ".data.rel.local.DW.ref._ZTISt9bad_alloc"
    target = sections(data)[".rela"+slot][0]
    data[target+16] = 1
    rest = ["driver.o", "relay.o", "thrower.o"]
    link(ref, "good", hosted("middle.o", *rest))
    changed_input(ref, "good", data, *hosted("bad.o", *rest))
    link(ref, "good", hosted("driver.o", "middle.o", *rest[1:]))
    compare_file(ref, "good", *hosted("driver.o", "bad.o", *rest[1:]))


def programs(ref, bald):
    for k, flags in enumerate([["-O2", "-ffunction-sections", "-fdata-sections"],
                               ["-O1", "-fno-plt"]]):
        for name, body in [("driver", DRIVER), ("middle", MIDDLE), ("thrower", THROWER)]:
            run("g++", "-std=c++17", "-fPIE", *flags, "-x", "c++", "-c", "-",
                "-o", name+".o", source=body)
        run("gcc", "-fPIE", "-fexceptions", *flags, "-x", "c", "-c", "-", "-o", "relay.o",
            source=RELAY)
        objects = ["driver.o", "relay.o", "middle.o", "thrower.o"]
        invalid(ref)
        for i, inputs in enumerate([objects, objects[::-1], objects[2:]+objects[:2]]):
            out = Path(f"program-{k}-{i}")
            args = hosted("-z", "now" if i == 1 else "lazy", *inputs)
            link(ref, out, args)
            inspect(ref, out, args, inputs)
            exercise(out, True)
        for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("g++", "-pie", option, "-o", "other", *objects)
            exercise(Path("other"), True)
            compare_linked(ref, "other")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        programs(ref, bald)
    print("Lean multi-object C++ rethrows, C frames, shared COMDAT references and TLS passed")


if __name__ == "__main__":
    main()
