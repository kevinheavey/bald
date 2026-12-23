"""Compare static programs of GNU ld, LLD and Bald with the plan of the Lean linker.

Such a program has no dynamic section, so everything that its startup code finds through
symbols has to be right: initializers, relocations for indirect functions and unwind records.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_reference_tools import require, run, symbols
from system_link import Bench
from system_link_compare import address, followed

MAIN = """
#include <stdio.h>
#include <string.h>
static int seven(void) { return 7; }
static int (*pick(void))(void) { return seven; }
static int chosen(void) __attribute__((ifunc("pick")));
__attribute__((constructor)) static void up(void) { puts("up"); }
__attribute__((destructor)) static void down(void) { puts("down"); }
static _Thread_local int mine = 3;
int main(int argc, char **argv) { printf("%d %zu\\n", chosen()+mine, strlen(argv[0])); return 0; }
"""
# What an earlier version can leave in a file.
LEFT = {
    "gone": "__attribute__((constructor)) static void gone(void) { puts(\"gone\"); }",
    "resolver": """static int one(void) { return 1; }
static int (*choose(void))(void) { return one; }
static int gone(void) __attribute__((ifunc("choose")));
static __attribute__((used)) int (*user)(void) = gone;""",
}
THROW = """
#include <stdexcept>
#include <string>
#include <cstdio>
struct Loud { ~Loud() { puts("unwound"); } };
__attribute__((noinline)) int deep(int n) { Loud loud; if (n > 2) throw std::runtime_error("deep"); return n; }
int main(int argc, char **) { try { return deep(argc+5); } catch (std::exception &e) { return std::string(e.what()) != "deep"; } }
"""


def frame(data, code):
    """The position of the unwind record of a function."""
    base, start = address(data, ".eh_frame")
    p = start
    while size := struct.unpack_from("<I", data, p)[0]:
        # Every function here has PC-relative addresses of four bytes.
        if struct.unpack_from("<I", data, p+4)[0]:
            pc = base+p+8-start+struct.unpack_from("<i", data, p+8)[0]
            if pc == code and struct.unpack_from("<I", data, p+12)[0]:
                return p
        p += 4+size
    raise AssertionError("no unwind record")


def damages(check, out, args, bad):
    good = out.read_bytes()
    names, table = symbols(str(out)), sections(good)
    count = 0

    def reject(spot, value, size=1):
        nonlocal count
        data = bytearray(good)
        data[spot:spot+size] = value.to_bytes(size, "little")
        require(data != good, (out, spot, "no damage"))
        bad.write_bytes(data)
        check(bad, args, failure="link-reference: ")
        count += 1

    def flip(spot):
        reject(spot, good[spot] ^ 1)
    [relocations] = [n for n in (".rela.plt", ".rela.dyn", ".rela.iplt") if n in table and table[n][1]]
    base, at = address(good, relocations)
    size = table[relocations][1]
    # The place, type and resolver of the first and last one.
    for p in (at, at+size-24):
        for field in (0, 8, 16):
            flip(p+field)
    array, spot = address(good, ".init_array")
    flip(spot)
    flip(table[".fini_array"][0])
    flip(table[".init"][0]+4)
    flip(24)
    record = frame(good, names["main"][0])
    for field in (8, 12, 17):
        flip(record+field)
    # The code compares pointers with the ends of both tables. It has the address in an
    # instruction, as a distance or an absolute value, or in the GOT.
    low, first = address(good, ".text")
    end_of_text = first+table[".text"][1]
    ends = {base+size: 24, array+table[".init_array"][1]: 8}
    seen = set()
    for p in range(first, end_of_text-3):
        word, = struct.unpack_from("<i", good, p)
        for end in (word, low+p-first+4+word):
            if end in ends:
                reject(p, (word-ends[end]) % 2**32, 4)
                seen.add(end)
    start, length = table[".got"]
    for p in range(start, start+length, 8):
        end, = struct.unpack_from("<Q", good, p)
        if end in ends:
            reject(p, end-ends[end], 8)
            seen.add(end)
    require(len(seen) == 2, (out, "no reference to the end of a table"))
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    tool = options.reference.resolve().with_name("LinkReferenceCompare")

    def check(path, args, failure=None):
        return followed(tool, path, args, failure)

    def compile_(cc, source, out, *flags):
        run(cc, "-O1", "-ffunction-sections", *flags, "-xc++" if cc == "g++" else "-xc", "-c", "-", "-o", str(out), source=source)

    def program(who, where):
        where.mkdir()
        linker = bench.linkers[who]
        out, obj = where/"out", str(where/"a.o")
        for kind, flags in (("-static", ["-fno-pie"]), ("-static-pie", ["-fPIE"])):
            for cc, source in (("g++", THROW), ("gcc", MAIN)):
                compile_(cc, source, obj, *flags)
                args = bench.argv(cc, kind, obj, "-o", str(out))
                run(linker, *args)
                run(out)
                check(out, args)
            if kind == "-static":
                count = damages(check, out, args, where/"bad")
            for extra in LEFT.values():
                compile_("gcc", MAIN+extra, obj, *flags)
                run(linker, *args)
                check(out, args)
                compile_("gcc", MAIN, obj, *flags)
                check(out, args, failure="link-reference: ")
        return count

    with tempfile.TemporaryDirectory(prefix="link-static-") as root, ThreadPoolExecutor(4) as pool:
        jobs = [pool.submit(program, who, Path(root)/who) for who in bench.linkers]
        damaged = sum(job.result() for job in jobs)
    print(f"compared {8*len(jobs)} static programs from {len(jobs)} linkers, and rejected {4*len(jobs)} stale "
          f"and {damaged} damaged files")


if __name__ == "__main__":
    main()
