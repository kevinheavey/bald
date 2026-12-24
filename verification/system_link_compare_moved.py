"""Compare files that Bald has patched with the plan of the Lean linker.

Each edit makes Bald move functions and leave jumps at their old addresses. The
result has to compare equal to a plan of the current inputs alone, without the
earlier links. A file with a wrong jump, or from before an edit, has to be rejected.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_reference_tools import at, refuse_copies, require, run, symbols, verdicts
from system_link import Bench

MAIN = """
#include <stdio.h>
int grow(int), other(int), step(int), report(void);
extern int (*table[3])(int);
int main(void) {
    int (*p)(int) = grow;
    printf("%d %d %d %d %d\\n", grow(2), other(3), step(4), p == table[0], table[1](5));
    return report();
}
"""
# `step` only jumps, as the code that a moved function leaves does.
EDITS = [
    ("int grow(int x) { return x+1; }",
     "int other(int x) { return x*2+grow(x); }", ""),
    ("int grow(int x) { for (int i = 0; i < x; i++) { x += i*3; printf(\"loop %d %d\\n\", i, x); } return x+7; }",
     "int other(int x) { return x*2+grow(x); }", ""),
    ("int grow(int x) { return x+3; }",
     "int other(int x) { puts(\"other\"); puts(\"more\"); return x*2+grow(x)*grow(x+1); }", ""),
    ("int grow(int x) { return x+3; }",
     "int other(int x) { puts(\"most\"); return x*2+grow(x)*grow(x+1); }", "static int more[200]; int *keep(int n) { return more+n; }"),
    ("int grow(int x) { puts(\"g\"); puts(\"h\"); puts(\"i\"); return x+(grow == 0); }",
     "int other(int x) { return x; }", ""),
]
# Bald makes a full link if a library function becomes unused.
TAIL = """
void uses(void) { printf("%d\\n", 1); puts(""); }
int step(int x) { return other(x); }
int (*table[3])(int) = {grow, other, step};
"""
REPORT = "int report(void) { return 0; }\n"
# A distance from the start of a table, as for `switch`. With its addend, the field leads to
# four bytes before `other`. That is no operand, so it says nothing about the address of `other`.
SPOTS = """
static __attribute__((used, alias("other"))) int near(int);
extern const int spots[] __attribute__((visibility("hidden")));
asm(".pushsection .rodata.spots,\\"a\\"\\n.balign 4\\nspots: .long 1, near-spots-8\\n.popsection");
int report(void) { return spots[0] != 1; }
"""

# What the first version leaves in a file, although nothing in the second one leads to it.
STAY = """
#define ENTRY(n) __attribute__((section("registry"), used, aligned(4))) static int entry##n = n;
ENTRY(1) ENTRY(2)
extern int __start_registry[], __stop_registry[];
extern char _end[];
char *last = _end;
static int seven(void) { return 7; }
static int (*pick(void))(void) { return seven; }
static int chosen(void) __attribute__((ifunc("pick")));
int old(void);
int first(void);
int main(void) {
    int sum = first() + chosen();
    for (int *p = __start_registry; p < __stop_registry; p++) sum += *p;
    return sum - 11;
}
"""
LEFT = {
    "unexpected export `gone'": "int gone(void) { return 1; }",
    "nothing provides `old'": "static __attribute__((used)) int gone(void) { return old(); }",
    "unknown resolver": """static int one(void) { return 1; }
static int (*choose(void))(void) { return one; }
static int gone(void) __attribute__((ifunc("choose")));
static __attribute__((used)) int (*user)(void) = gone;""",
    "registry": "ENTRY(3)",
}


def leftovers(bench, check, where):
    """Compare a file with inputs that no longer have something unused."""
    where = where/"left"
    where.mkdir()
    library, obj = str(where/"liba.so"), str(where/"a.o")

    def provide(source):
        run("gcc", "-shared", "-fPIC", "-xc", "-", "-Wl,-soname,liba.so", "-o", library, source=source)

    def compile_(source):
        run("gcc", "-O1", "-fPIE", "-ffunction-sections", "-fdata-sections", "-xc", "-c", "-", "-o", obj, source=source)
    both = "int old(void) { return 1; } int first(void) { return 1; }"
    for who, linker in bench.linkers.items():
        out = where/who
        args = bench.argv("gcc", "-pie", "-rdynamic", obj, library, f"-Wl,-rpath,{where}", "-o", str(out))
        for reason, extra in LEFT.items():
            provide(both)
            compile_(STAY+extra)
            run(linker, *args)
            check(out, args)
            if "registry" not in reason:
                run(out)
            provide(both.split("}")[1]+"}")
            compile_(STAY)
            check(out, args, failure=reason)
        provide(both)
        run(linker, *args)
        check(out, args)
        data = bytearray(out.read_bytes())
        rows = [row.split() for row in run("readelf", "-rW", str(out)).splitlines()]
        site = f"{symbols(str(out))['last'][0]:016x}"
        old, = [int(row[-1], 16) for row in rows if row and row[0] == site]
        spots = [p for p in range(0, len(data)-7, 8) if data[p:p+8] == struct.pack("<Q", old)]
        for p in spots:
            struct.pack_into("<Q", data, p, old-0x100)
        (where/"bad").write_bytes(data)
        check(where/"bad", args, failure="`_end' leaves out a section")
    return len(bench.linkers)*(len(LEFT)+1)


def redirect(data, spot, delta):
    old, = struct.unpack_from("<i", data, spot)
    struct.pack_into("<i", data, spot, old+delta)


def jumps_to(data, body):
    """The addresses of the jump instructions in the code of a file that lead to an address."""
    start, count = struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<H", data, 56)[0]
    for i in range(count):
        kind, flags, off, addr, _, size = struct.unpack_from("<IIQQQQ", data, start+56*i)
        p = off-1
        while kind == 1 and flags & 1 and (p := data.find(b"\xe9", p+1, off+size-4)) >= 0:
            here = addr+p-off
            if here+5+struct.unpack_from("<i", data, p+1)[0] == body:
                yield here


def damages(check, out, args, shared):
    """Change what a caller of the old address of `grow` depends on."""
    good = out.read_bytes()
    names = symbols(str(out))
    grow, other = names["grow"][0], names["other"][0]
    # Nothing in the program itself ends in a jump to it.
    left = list(jumps_to(good, grow))
    if not left:
        return 0
    old, = left
    jump = at(good, old)
    if good[jump-4:jump] == bytes.fromhex("f30f1efa"):
        old -= 4
    if shared:
        # Everyone finds the function by its export, so nothing uses the jump. The
        # export may name it all the same, and then the jump has to be right.
        rows = [row.split() for row in run("readelf", "-SW", str(out)).replace("[ ", "[").splitlines()]
        start, size = next((int(row[4], 16), int(row[5], 16)) for row in rows if row[1:2] == [".dynsym"])
        data = bytearray(good)
        places = [p+8 for p in range(start, start+size, 24) if struct.unpack_from("<Q", data, p+8)[0] == grow]
        require(len(places) == 1, (out, "no single export"))
        struct.pack_into("<Q", data, places[0], old)
        good = bytes(data)
        out = out.with_name(out.name+"-jump")
        out.write_bytes(good)
        check(out, args)

    copies = []

    def reject(change):
        data = bytearray(good)
        change(data)
        copies.append(data)
    reject(lambda d: redirect(d, jump+1, other-grow))
    reject(lambda d: redirect(d, jump+1, 1))
    reject(lambda d: d.__setitem__(jump, 0xe8))
    if jump != at(good, old):
        reject(lambda d: d.__setitem__(jump-4, 0x90))
    refuse_copies(check.tool, out, good, copies, args)
    # Pointers to one function have to agree. In a library the loader has the only one.
    if shared:
        return 1
    copies = []
    p = -1
    while (p := good.find(struct.pack("<Q", grow), p+1)) >= 0:
        data = bytearray(good)
        struct.pack_into("<Q", data, p, old)
        copies.append(data)
    if any("two addresses for one function" in (text or "") for text in verdicts(check.tool, out, good, copies, args)):
        return 1
    raise AssertionError((out, "no pointer with the new address"))


class Check:
    def __init__(self, tool):
        self.tool = tool

    def __call__(self, path, args, failure=None):
        return run(self.tool, path, *args, failure=failure)


def history(bench, check, where, name, compile_flags, driver, shared):
    """Link after each edit, and compare each file with each version of the inputs."""
    where = where/name
    where.mkdir()
    names = ("ld.lld", "lld") if "lld" in name else ("ld.bfd", "bald")
    linker = where/names[0]
    linker.symlink_to(bench.linkers["bald"])
    env = {**os.environ, "BALD_INTERNAL_REPLACE_SPACING": "0", "BALD_CACHE": str(where/"cache")}
    main, edit = str(where/"main.o"), str(where/"edit.o")
    run("gcc", *compile_flags, "-xc", "-c", "-", "-o", main, source=MAIN)
    out = where/"out"
    inputs = [edit] if shared else [main, edit]
    args = [a for a in bench.argv("gcc", *driver, *inputs, "-Wl,--incremental", "-o", str(out))]
    report = REPORT if "-ffunction-sections" in compile_flags else SPOTS
    files, objects, moves, damaged = [], [], 0, 0
    for n, (grow, other, extra) in enumerate(EDITS):
        code = "#include <stdio.h>\nint grow(int);\n" + extra + grow + other + TAIL + report
        run("gcc", *compile_flags, "-xc", "-c", "-", "-o", edit, source=code)
        p = subprocess.run([linker, "--stats", "--no-fork", *args], env=env, text=True, capture_output=True)
        require(p.returncode == 0, (name, n, p.stderr))
        moves += "replace-link" in p.stderr
        check(out, args)
        if not shared:
            run(out)
        kept = where/f"out{n}"
        kept.write_bytes(out.read_bytes())
        kept.chmod(0o755)
        files.append(kept)
        objects.append(Path(edit).read_bytes())
        damaged += damages(check, kept, args, shared)
    for i, data in enumerate(objects):
        Path(edit).write_bytes(data)
        for j in (i-1, i, i+1):
            if 0 <= j < len(files):
                check(files[j], args, failure=None if i == j else "link-reference: ")
    require(moves >= 2 and damaged >= 1, (name, "too few moved functions", moves, damaged))
    return moves, damaged


# Inline functions that the last file always has a copy of, and the first one in turn.
INLINE = ["inline int %s(int x) { int y = seen(x+%d); return y*3+seen(x); }\n" % copy for copy in [("one", 1), ("two", 2)]]
USER = "int seen(int); "+"".join(INLINE)+"int seen(int x) { return x+1; } int user(int x) { return one(x)+two(x); }"


def outlived(bench, check, where, name, protection):
    """An earlier file gets a copy of an inline function, so an unchanged file's copy gives way. Its old
    unwind record can stay with the jump there."""
    where = where/f"outlived{name}"
    where.mkdir()
    linker = where/"ld.bfd"
    linker.symlink_to(bench.linkers["bald"])
    env = {**os.environ, "BALD_INTERNAL_REPLACE_SPACING": "0", "BALD_CACHE": str(where/"cache")}
    first, last, out = str(where/"first.o"), str(where/"last.o"), where/"out"
    args = [a for a in bench.argv("g++", "-pie", first, last, "-Wl,--incremental", "-o", str(out))]

    def compile_(source, path):
        run("g++", "-O0", "-fPIE", protection, "-xc++", "-c", "-", "-o", path, source=source)
    compile_(USER, last)
    left = 0
    for i in [0, 0, 1, 0, 1]:
        call = ["one(3) != 19", "two(3) != 22"][i]
        compile_(f"int seen(int); int user(int); {INLINE[i]} int main(void) {{ return {call} || user(3) != 41; }}", first)
        p = subprocess.run([linker, "--stats", "--no-fork", *args], env=env, text=True, capture_output=True)
        require(p.returncode == 0, (name, p.stderr))
        check(out, args)
        run(out)
        good = out.read_bytes()
        for spot in old_records(good, out):
            left += 1
            # The caller's frame may not change before the jump.
            data = bytearray(good)
            data[spot] = 0x40
            (where/"bad").write_bytes(data)
            check(where/"bad", args, failure="incorrect unwind information")
    require(left, (name, "no old unwind record at a jump"))


def old_records(data, path):
    """Where the unwind records of a file that cover a jump to a moved inline function first change the address."""
    row = next(row.split() for row in run("readelf", "-SW", str(path)).replace("[ ", "[").splitlines() if ".eh_frame_hdr" in row)
    base = int(row[3], 16)
    table = at(data, base)
    count, = struct.unpack_from("<I", data, table+8)
    rows = dict(struct.unpack_from("<ii", data, table+12+8*i) for i in range(count))
    names = symbols(str(path))
    for name in ("_Z3onei", "_Z3twoi"):
        for jump in jumps_to(data, names[name][0]):
            for start in (jump, jump-4):
                if start-base in rows and data[(spot := at(data, base+rows[start-base])+17)] >> 6 == 1:
                    yield spot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    check = Check(options.reference.resolve().with_name("LinkReferenceCompare"))
    protect = ["-fcf-protection=full"]
    cases = [(f"{kind}{tag}", ["-O1", *flags, *more], driver, kind == "shared")
             for kind, flags, driver in [
                 ("pie", ["-fPIE"], ["-pie"]), ("no-pie", ["-fno-pie"], ["-no-pie"]),
                 ("exports", ["-fPIE"], ["-pie", "-rdynamic"]), ("shared", ["-fPIC"], ["-shared"]),
                 ("static", ["-fno-pie"], ["-static"]), ("static-lld", ["-fno-pie", "-ffunction-sections"], ["-static"]),
                 ("static-pie", ["-fPIE"], ["-static-pie"]),
                 ("lld", ["-fPIE", "-ffunction-sections"], ["-pie", "-Wl,--gc-sections"])]
             for tag, more in [("", []), ("-ibt", protect)]]
    with tempfile.TemporaryDirectory(prefix="link-moved-") as root, ThreadPoolExecutor(4) as pool:
        left = pool.submit(leftovers, bench, check, Path(root))
        kept = [pool.submit(outlived, bench, check, Path(root), tag, more) for tag, more in [("", "-fcf-protection=none"), ("-ibt", *protect)]]
        jobs = [pool.submit(history, bench, check, Path(root), *case) for case in cases]
        results = [job.result() for job in jobs]
        for job in kept:
            job.result()
    print(f"compared {len(EDITS)*len(cases)} files after {sum(m for m, _ in results)} moves, "
          f"and rejected stale files and {sum(d for _, d in results)} with damaged jumps "
          f"and {left.result()} with something left over")


if __name__ == "__main__":
    main()
