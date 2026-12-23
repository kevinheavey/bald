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

THREAD = """
OWN __thread int own = 5, table[4] = {1, 2};
static __thread long count, rest[3];
extern __thread OTHER int errno_like;
int *first(int n) { return &table[n]; }
long bump(void) { rest[1]++; return ++count + own + rest[1]; }
int *outside(void) { return &errno_like; }
"""
OUTSIDE = "__thread int filler[3] = {1}, errno_like = 7, wrong = 8;"
USER = """
int *first(int); long bump(void); int *outside(void);
int main(void) { return *first(1) == 2 && bump() == 7 && bump() == 9 && *outside() == 7 ? 0 : 1; }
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


OPERANDS = """
.section .note.GNU-stack,"",@progbits
.data
value: .long 7
.globl shown
shown: .long 9
.text
one: ret
.globl main
main:
  push %r12
  mov value@GOTPCREL(%rip),%r12
  mov value@GOTPCREL(%rip),%rcx
  cmp value@GOTPCREL(%rip),%r12
  jne 1f
  xor shown@GOTPCREL(%rip),%r12
  sub shown@GOTPCREL(%rip),%rcx
  test value@GOTPCREL(%rip),%rcx
  # The older relocation, for a load and a call.
  .byte 0x4c,0x8b,0x05
  .reloc .,R_X86_64_GOTPCREL,shown-4
  .long 0
  .byte 0xff,0x15
  .reloc .,R_X86_64_GOTPCREL,one-4
  .long 0
  mov (%r8),%eax
  sub $9,%eax
  # The second name in the table, whose addend is a place in the table.
  lea names(%rip),%rdx
  movslq 4(%rdx),%rcx
  cmpb $'b',(%rcx,%rdx)
  jne 1f
  pop %r12
  ret
1: ud2
.section .rodata.names,"a"
names: .long first-names, second-names
.section .rodata.str1.1,"aMS",@progbits,1
first: .string "a"
second: .string "b"
"""


def operands(bench, check, where):
    """Instructions that linkers change if they know the address."""
    obj = where/"operands.o"
    run("as", "-o", str(obj), source=OPERANDS)
    for kind in ("-pie", "-no-pie"):
        for who, linker in bench.linkers.items():
            out = where/(who+kind)
            args = bench.argv("gcc", kind, str(obj), "-o", str(out))
            run(linker, *args)
            run(out)
            check(out, args)
            # Any change to an opcode, a register or a prefix is one of meaning.
            good = out.read_bytes()
            start = good.index(b"\x41\x54", sections(good)[".text"][0])+2
            stop = good.index(b"\x41\x8b\x00\x83", start)
            for spot in range(start, stop):
                data = bytearray(good)
                data[spot] ^= 8
                (where/"bad").write_bytes(data)
                check(where/"bad", args, failure="link-reference: ")


def threads(bench, check, clang, where):
    """One job for each model of thread-local access, in programs and libraries."""
    [outside, user] = compile_all("gcc", [OUTSIDE, USER], ["-fPIC"], where)
    library = where/"libouter.so"
    run("gcc", "-shared", outside, "-Wl,-soname,libouter.so", "-o", str(library))
    models = ["global-dynamic", "local-dynamic", "initial-exec"]
    flags = [("gcc", ["-ftls-model="+m, "-mtls-dialect="+d, *plt]) for m in models for d in ("gnu", "gnu2")
             for plt in ([], ["-fno-plt"])] + [(clang, ["-ftls-model="+m]) for m in models]

    def model(n, cc, options):
        folder = where/str(n)
        folder.mkdir()
        # Only the general model can reach a variable of another module by itself.
        visible = ["-DOWN=", "-DOTHER="] if "local-dynamic" not in options[0] else [
            '-DOWN=__attribute__((visibility("hidden")))', '-DOTHER=__attribute__((tls_model("initial-exec")))']
        [obj] = compile_all(cc, [THREAD], ["-O2", "-fPIC", *options, *visible], folder)
        for kind in ("-shared", "-pie", "-no-pie"):
            inputs = [obj, str(library)] + ([user] if kind != "-shared" else [])
            for who, linker in bench.linkers.items():
                out = folder/f"{who}{kind}"
                args = bench.argv("gcc", kind, *inputs, f"-Wl,-rpath,{where}", "-o", str(out))
                run(linker, *args)
                if kind != "-shared":
                    run(out)
                check(out, args)
                if "-fno-plt" not in options:
                    broken(check, out, args, folder/"bad")
    def lazy():
        """A library without storage of its own, which GNU ld gives lazy descriptors."""
        folder = where/"lazy"
        folder.mkdir()
        source = "extern __thread int errno_like; int *outside(void) { return &errno_like; }"
        [obj] = compile_all("gcc", [source], ["-O2", "-fPIC", "-mtls-dialect=gnu2"], folder)
        args = ["-shared", "-z", "lazy", "--eh-frame-hdr", obj, str(library)]
        for who, linker in bench.linkers.items():
            out = folder/who
            run(linker, *args, "-o", str(out))
            check(out, args)
        data = (folder/"gnu").read_bytes()
        table = sections(data)
        at, size = table[".dynamic"]
        tags = {struct.unpack_from("<Q", data, p)[0]: p for p in range(at, at+size, 16)}
        code, word = tags[0x6ffffef6], tags[0x6ffffef7]
        start, _ = table[".plt"]
        # Its address, either tag, and its two instructions after ENDBR64.
        for spot in (code, code+8, word, word+8, start+16, start+22, start+28):
            bad = bytearray(data)
            bad[spot] ^= 1
            (folder/"bad").write_bytes(bad)
            check(folder/"bad", args, failure="link-reference: ")
    return [(lazy,)] + [(model, n, cc, options) for n, (cc, options) in enumerate(flags)]


def broken(check, out, args, bad):
    """Change each kind of field that a thread-local access can depend on."""
    good = out.read_bytes()
    table = sections(good)
    text, size = table[".text"]
    spots = []
    # A field of the block, in code, and what the loader gets to store.
    for pattern, delta in [(b"\x64\x48\x8b\x04\x25", 5), (b"\x64\x48\x8b", 1)]:
        at = good.find(pattern, text, text+size)
        if at >= 0:
            spots.append(at+delta)
    at, length = table[".rela.dyn"]
    for p in range(at, at+length, 24):
        kind, = struct.unpack_from("<I", good, p+8)
        # The loader ignores the addend of a request for a module.
        if kind in (16, 17, 18, 36):
            spots += [p+8, p+12] + ([p+16] if kind != 16 else [])
    ph = [p for p in segments(good) if struct.unpack_from("<I", good, p)[0] == 7]
    require(len(ph) == 1, (out, "missing TLS segment"))
    spots += [ph[0]+16, table[".tdata"][0]+4]
    if out.name.endswith("-shared"):
        # What the loader reads to find a definition: its type and size, and
        # the end of the hash table.
        at, length = table[".dynsym"]
        row = next(p for p in range(at, at+length, 24) if struct.unpack_from("<H", good, p+6)[0])
        spots += [row+4, row+16, sum(table[".gnu.hash"])-1]
    for spot in spots:
        data = bytearray(good)
        data[spot] ^= 0x80 if spot == ph[0]+16 else 1
        bad.write_bytes(data)
        check(bad, args, failure="link-reference: ")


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
            # Bald has the order of LLD by default. It decides which archive members come first.
            order = ["--flavor=ld.lld"] if who in ("lld", "bald") else []
            text = check(where/who, order+args)
            require("dynamic and" in text and ("Compared 0 " in text) == ("static" in where.name), (who, text))

    with tempfile.TemporaryDirectory(prefix="link-compare-") as root, ThreadPoolExecutor(4) as pool:
        def folder(name):
            (Path(root)/name).mkdir()
            return Path(root)/name
        jobs = [pool.submit(damages, bench, check, folder("damages")),
                pool.submit(libraries, bench, check, folder("libraries"))]
        jobs.append(pool.submit(operands, bench, check, folder("operands")))
        models = [pool.submit(*job) for job in threads(bench, check, options.clang, folder("threads"))]
        jobs += [pool.submit(program, folder(name), cc, sources, flags, ld)
                 for name, cc, sources, flags, ld, _ in programs(options.clang)]
        for job in [*jobs, *models]:
            job.result()
    print(f"compared {len(jobs)-3} programs, {12*(len(models)-1)} files with thread-local accesses and 6 libraries from four linkers, and rejected damaged files")


if __name__ == "__main__":
    main()
