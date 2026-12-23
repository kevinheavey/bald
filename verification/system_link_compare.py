"""Compare the files of GNU ld, LLD and Bald with the plan of the Lean linker.

Every linker gets the exact command of the compiler driver. A file with one
wrong reference, although still well formed, has to be rejected.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_unwind import records
from link_reference_tools import require, run
from system_link import Bench, OLD, compile_all, programs

LIBRARY = """
#include <math.h>
#include <stdlib.h>
extern char **environ;
double (*saved)(double) = sqrt;
char ***where(void) { return &environ; }
int own(int n) { return abs(n)+1; }
static int hidden(int n) { return own(n)*2; }
int (*table[])(int) = {own, hidden};
double both(double x) { return sqrt(x)+cbrt(x)+saved(x)+hidden(3); }
"""
CALLER = """
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    char *text = strdup(argv[0]);
    size_t n = strlen(text);
    free(text);
    return n == 0;
}
"""


def segments(data):
    start, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    return [start+56*i for i in range(count)]


def address(data, name):
    """The address of a section, and its position in the file."""
    table, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    strings, = struct.unpack_from("<Q", data, table+64*names+24)
    for p in range(table, table+64*count, 64):
        at = strings+struct.unpack_from("<I", data, p)[0]
        if data[at:data.index(0, at)] == name.encode():
            return struct.unpack_from("<QQ", data, p+16)
    raise AssertionError(name)


def calls(data, code):
    """Positions in main of calls to PLT entries."""
    low, off = address(data, ".text")
    names = [n for n in (".plt.sec", ".plt", ".iplt") if n in sections(data)]
    ranges = [(address(data, n)[0], sections(data)[n][1]) for n in names]
    at = data.index(code, off)
    found = []
    for p in range(at, at+300):
        if data[p] == 0xe8:
            target = low+p-off+5+struct.unpack_from("<i", data, p+1)[0]
            if any(a <= target < a+n for a, n in ranges):
                found.append((p+1, target))
    return found


def data_offset(data, code):
    """How far the code is from the start of .text."""
    return data.index(code)-address(data, ".text")[1]


def damages(bench, check, where):
    [obj] = compile_all("gcc", [CALLER], ["-O0", "-fPIE"], where)
    pos, _ = sections(Path(obj).read_bytes())[".text"]
    code = Path(obj).read_bytes()[pos:pos+12]
    for who in ("gnu", "lld", "bald", "reference"):
        out = where/who
        args = bench.argv("gcc", obj, "-Wl,-z,lazy,-rpath,/first", "-o", str(out))
        run(bench.linkers[who], *args)
        check(out, args)
        good = out.read_bytes()

        def reject(change, reason, name):
            data = bytearray(good)
            change(data)
            require(data != good, (who, name, "no damage"))
            (where/"bad").write_bytes(data)
            check(where/"bad", args, failure=reason)

        def redirect(data):
            (first, a), (_, b) = calls(good, code)[:2]
            require(a != b, "expected two functions")
            old, = struct.unpack_from("<i", good, first)
            struct.pack_into("<i", data, first, old+b-a)
        reject(redirect, "reference to `strdup' differs", "call")

        def opcode(data):
            data[data.index(code)+1] ^= 1
        reject(opcode, "changed caller instructions", "code")

        def slot(data):
            at = sections(good)[".got.plt"][0]+24
            data[at] ^= 1
        reject(slot, "PLT resolver path differs", "slot")

        def swap(data):
            at = sections(good)[".rela.plt"][0]
            a, b = good[at+8:at+16], good[at+32:at+40]
            data[at+8:at+16], data[at+32:at+40] = b, a
        reject(swap, "differs", "relocation")

        def writable(data):
            for p in segments(good):
                if struct.unpack_from("<II", good, p) == (1, 5):
                    data[p+4] |= 2
        reject(writable, "unmapped or writable code", "permission")

        rows = {pc: (key, fde) for pc, key, fde in records(good)}
        main = address(good, ".text")[0]+data_offset(good, code)
        key, fde = rows[main]

        def range_(data):
            data[fde+12] ^= 1
        reject(range_, "different frame record", "frame size")

        def rule(data):
            data[fde+17] ^= 1
        reject(rule, "different frame record", "frame instruction")

        def table(data):
            data[key+4] ^= 4
        reject(table, "unwind information", "search table")

        def path(data):
            at = good.index(b"/first\0")
            data[at+1] ^= 1
        reject(path, "dynamic search paths differ", "path")
        check(out, [*args, "-rpath", "/second"], failure="dynamic search paths differ")


def libraries(bench, check, where):
    [plain] = compile_all("gcc", [LIBRARY], ["-O2", "-fPIC"], where)
    direct = str(where/"direct.o")
    run("gcc", "-O2", "-fPIC", "-fno-plt", "-c", str(where/"s0.c"), "-o", direct)
    for obj in (plain, direct):
        for flags in ([], ["-Wl,-Bsymbolic"], ["-Wl,-z,now"]):
            for who in bench.linkers:
                out = where/f"{who}.so"
                args = bench.argv("gcc", "-shared", obj, "-lm", *flags, "-o", str(out))
                run(bench.linkers[who], *args)
                check(out, args)
                if flags == ["-Wl,-Bsymbolic"]:
                    check(out, [a for a in args if a != "-Bsymbolic"], failure="symbolic binding differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    tool = options.reference.resolve().with_name("LinkReferenceCompare")

    def check(path, args, failure=None):
        return run(tool, path, *args, failure=failure)

    def program(where, cc, sources, flags, ld):
        objects = compile_all(cc, sources, flags, where)
        for who, linker in bench.linkers.items():
            if who == "lld" and sources == [OLD]:
                continue
            args = bench.argv(cc, *objects, *ld, "-o", str(where/who))
            run(linker, *args)
            text = check(where/who, args)
            require("dynamic and" in text and "Compared 0 " not in text, (who, text))

    with tempfile.TemporaryDirectory(prefix="link-compare-") as root, ThreadPoolExecutor(4) as pool:
        def folder(name):
            (Path(root)/name).mkdir()
            return Path(root)/name
        jobs = [pool.submit(damages, bench, check, folder("damages")),
                pool.submit(libraries, bench, check, folder("libraries"))]
        jobs += [pool.submit(program, folder(name), cc, sources, flags, ld)
                 for name, cc, sources, flags, ld, _ in programs(options.clang) if "static" not in name]
        for job in jobs:
            job.result()
    print(f"compared {len(jobs)-2} programs and 6 libraries from four linkers, and rejected damaged files")


if __name__ == "__main__":
    main()
