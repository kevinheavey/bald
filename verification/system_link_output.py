"""Symbols, debug information and output options through the gcc and clang drivers."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
from pathlib import Path
import re
import struct
import tempfile

from link_identical import ALWAYS, FLAGS, FUNCTIONS, NEVER, addresses
from link_output import debug, headers, table, warnings
from link_reference_tools import require, run
from system_link import CXX, SORT, WORK, Bench, compile_all, observe

SESSION = ["break compare", "run", "info args", "bt 1", "ptype a", "up", "delete", "break area", "continue", "bt", "print r"]
LAMBDA = ["break Derived::value", "run", "bt", "print *this", "ptype Derived", "finish"]
KINDS = {"pie": ["-pie"], "no-pie": ["-no-pie"], "static-pie": ["-static-pie"], "static": ["-static"]}


def names(path):
    """Own functions and data of the program. Startup code differs by linker.
    GNU ld keeps the binding of weak hidden symbols, LLD makes them local."""
    return sorted((*s[:2], "LOCAL" if s[3] == "HIDDEN" else s[2]) for s in table(path) if s[1] in ("FUNC", "OBJECT", "TLS") and s[4] not in ("UND",))


def same_debug(bench, objects, cc, kind, flags, session, expect):
    seen = {}
    for who in ("reference", "gnu"):
        # GDB prints the name of the program.
        out = Path(who)/"program"
        out.parent.mkdir(exist_ok=True)
        out.unlink(missing_ok=True)
        bench.link(who, out, cc, *KINDS[kind], *objects, *flags)
        text = debug(out, session)
        seen[who] = [r for r in text.splitlines() if not r.startswith(("[", "Download", "warning"))]
    require(all(any(e in r for r in seen["reference"]) for e in expect), (kind, seen["reference"]))
    require(seen["reference"] == seen["gnu"], (kind, seen))
    warnings("reference/program")
    a, b = (dict.fromkeys(map(tuple, names(f"{w}/program"))) for w in ("reference", "gnu"))
    odd = [s for s in {*a} ^ {*b} if not s[0].startswith(("_", "completed", "frame_dummy", "crtstuff"))]
    require(not odd, (kind, odd[:20]))


def debugging(bench, clang):
    for cc, flags in (("gcc", ["-g", "-O1"]), (clang, ["-g", "-O1", "-gdwarf-4"]), ("gcc", ["-g", "-gz=zlib"])):
        for kind in KINDS:
            where = Path("debug")
            where.mkdir(exist_ok=True)
            objects = compile_all(cc, [SORT, WORK], [*flags, "-fno-pie" if kind == "no-pie" else "-fPIE"], where)
            same_debug(bench, objects, cc, kind, ["-lm", "-pthread"], SESSION, [", compare (a=", "s1.c"])
    where = Path("cxx")
    where.mkdir()
    objects = compile_all("g++", [CXX], ["-g"], where)
    for kind in ("pie", "static-pie", "static"):
        same_debug(bench, objects, "g++", kind, [], LAMBDA, [", Derived::value (this=", "Value returned is $2 = 7"])


def metadata(bench):
    where = Path("meta")
    where.mkdir()
    objects = compile_all("gcc", [SORT, WORK], ["-g", "-fPIE"], where)
    expected = None

    def link(*options, kind="pie", inputs=objects):
        nonlocal expected
        out = Path("out")
        out.unlink(missing_ok=True)
        text = bench.link("reference", out, "gcc", *KINDS[kind], *inputs, *(f"-Wl,{o}" for o in options), "-lm", "-pthread")
        got = observe(out.resolve())
        expected = expected or got
        require(got == expected and got[0] == 7, (options, got))
        warnings(out)
        return text

    link()
    require(".debug_info" in headers("out") and ".symtab" in headers("out"), "missing metadata")
    full = Path("out").stat().st_size
    link("-S")
    require(".symtab" in headers("out") and not any("debug" in h for h in headers("out")), headers("out"))
    link("-s")
    require(".symtab" not in headers("out") and not any("debug" in h for h in headers("out")), headers("out"))
    link("--compress-debug-sections=zlib")
    require("C" in headers("out")[".debug_info"][2] and Path("out").stat().st_size < full, headers("out"))
    require(", compare (" in debug("out", ["break compare", "run"]), "compressed debug information")
    link("-x")
    require(not any(s[0] == "total" for s in table("out")), "kept a local symbol")
    ids = set()
    for style, size in (("sha1", 40), ("md5", 32), ("uuid", 32), ("fast", 16), ("0x000102030405060708090a0b", 24)):
        link(f"--build-id={style}")
        found = re.search(r"Build ID: (\w+)", run("readelf", "-n", "out"))
        require(found and len(found[1]) == size and int(found[1], 16), (style, found))
        ids.add(found[1])
    require("000102030405060708090a0b" in ids and len(ids) == 5, ids)
    # A program without a C library takes other stages, unless its ID is short.
    (where/"start.s").write_text(".globl _start\n_start: mov $60, %eax\n mov $7, %edi\n syscall\n")
    run("gcc", "-c", where/"start.s", "-o", where/"start.o")
    for value in ("010203", "01020304", "0102030405"):
        out = Path("bare")
        run(bench.linkers["reference"], "-static", f"--build-id=0x{value}", "-o", out, where/"start.o")
        data = bytes.fromhex(value)
        require(struct.pack("<III4s", 4, len(data), 3, b"GNU")+data in out.read_bytes(), value)
        require(observe(out.resolve())[0] == 7, value)
    # Like GNU ld and LLD, a short ID has no padding. readelf warns about such a note.
    for who in bench.linkers:
        for kind in ("pie", "static"):
            out = Path("short")
            bench.link(who, out, "gcc", *KINDS[kind], *objects, "-Wl,--build-id=0x010203", "-lm", "-pthread")
            place = re.search(r"\.note\.gnu\.build-id\s+NOTE\s+\w+ (\w+) (\w+)", run("readelf", "-SW", out))
            require(place and int(place[2], 16) == 19, (who, kind, place))
            at = int(place[1], 16)
            require(out.read_bytes()[at:at+19] == b"\4\0\0\0\3\0\0\0\3\0\0\0GNU\0\1\2\3", (who, kind))
            require(observe(out.resolve())[0] == 7, (who, kind))
    link("--build-id=none")
    require("Build ID" not in run("readelf", "-n", "out"), "unwanted build ID")
    link("-Map=map")
    require(re.search(r"\.text.*s1\.o|s1\.o.*\.text", Path("map").read_text()), "link map")
    for kind in ("pie", "static-pie", "static"):
        link("--emit-relocs", kind=kind)
        require(".rela.text" in headers("out"), headers("out"))
    # Join the objects first, then link the result as usual.
    run(bench.linkers["reference"], "-r", "-m", "elf_x86_64", "-o", "joined.o", *objects)
    for kind in ("pie", "static-pie", "static"):
        link(kind=kind, inputs=["joined.o"])
        require(", compare (" in debug("out", ["break compare", "run"]), "debug information after -r")
    old = Path("old")
    old.mkdir()
    ctors = compile_all("gcc", ['__attribute__((section(".ctors"), used)) static void *p = (void *)&p; int live(void) {return 1;}'], [], old)
    bench.link("reference", Path("bad"), "gcc", *objects, *ctors, "-lm", "-Wl,-q", failure=".ctors")


def check_ids(data, sections, notes, joined, case):
    """Check every SHA-1 note and return the position of the linker's among them."""
    header = struct.pack("<III4s", 4, 20, 3, b"GNU")
    home = ".notes" if joined else ".note.gnu.build-id"
    loaded = []
    note_row = re.compile(r"\s*\[ *\d+\]\s+(\S+)\s+NOTE\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)"
                          r"\s+00\s+([A-Za-z]*)\s+0\s+0\s+\d+\s*")
    for line in sections.splitlines():
        if not re.search(r"\sNOTE\s", line):
            continue
        row = note_row.fullmatch(line)
        require(row, (case, line))
        start, size = int(row[2], 16), int(row[3], 16)
        require(start+size <= len(data), (case, line))
        if "A" not in row[4]:
            continue
        require(row[4] == "A", (case, line))
        loaded.append((row[1], data[start:start+size]))

    sizes = [len(d) for n, d in loaded if n == home]
    require(len(sizes) == 1 if joined else sizes == [36], (case, loaded))
    found = [(n, d[m.end():m.end()+20]) for n, d in loaded for m in re.finditer(header, d)]
    remaining = found.copy()
    for section, fill in notes:
        expected = (home if joined else section, bytes([fill])*20)
        require(expected in remaining, (case, loaded))
        remaining.remove(expected)
    # The remaining ID must be complete, nonzero and not a copy of an input.
    require(len(remaining) == 1 and remaining[0][0] == home, (case, loaded))
    value = remaining[0][1]
    require(len(value) == 20 and any(value) and sum(v == value for _, v in found) == 1, (case, loaded))
    return found.index(remaining[0])


def own_note(bench):
    """The build ID goes into the linker's own note, whatever notes the inputs have."""
    where = Path("notes")
    where.mkdir()
    reserved = ".note.bald.build-id"
    note = lambda name, fill=0x5a: f'.section {name},"a",@note\n.balign 4\n.long 4,20,3\n.asciz "GNU"\n.fill 20,1,{fill}\n'
    cases = {"reserved": [(reserved, 0x5a)], "longer": [(reserved+"..", 0x5a), (reserved, 0x5b)], "blank": [(reserved, 0)],
             "other": [(".note.other", 0x5a)]}
    # Discard the empty PROGBITS stack marker before the wildcard can take it
    # from crt1.o. As the first match it makes GNU ld give .notes that type.
    # Only LLD cannot read GNU ld's own script.
    script = run("ld.bfd", "-static", "--verbose").split("="*50)[1].strip("=\n")
    joined_notes = "  /DISCARD/ : { *(.note.GNU-stack) }\n  .notes : { *(.note.*) }"
    script, count = re.subn(r"(?m)^ *\.note\.gnu\.build-id.*$", joined_notes, script)
    require(count == 1, "the script of GNU ld has no build ID")
    (where/"joined.ld").write_text(script)
    (where/"start.s").write_text(".globl _start\n_start: mov $60, %eax\n mov $7, %edi\n syscall\n")
    main = compile_all("gcc", ["int main(void) { return 7; }"], [], where)
    run("gcc", "-c", where/"start.s", "-o", where/"start.o")
    joined = [*KINDS["static"], f"-Wl,-T,{where/'joined.ld'}"]
    reserved_positions = {}
    for name, notes in cases.items():
        source = where/f"{name}.s"
        source.write_text("".join(note(*n) for n in notes))
        run("gcc", "-c", source, "-o", where/f"{name}.o")
        for who in bench.linkers:
            forms = {"bare": None, "static": KINDS["static"], "pie": KINDS["pie"], **({"joined": joined} if who != "lld" else {})}
            for kind, flags in forms.items():
                out = where/"out"
                if flags is None:
                    run(bench.linkers[who], "-static", "--build-id=sha1", "-o", out, where/"start.o", where/f"{name}.o")
                else:
                    bench.link(who, out, "gcc", *flags, *main, where/f"{name}.o", "-Wl,--build-id=sha1")
                require(observe(out.resolve())[0] == 7, (who, name, kind))
                position = check_ids(out.read_bytes(), run("readelf", "-SW", out), notes, kind == "joined", (who, name, kind))
                if kind == "joined":
                    # Changing just the fill to zero must not move the stamp onto the input.
                    if name == "reserved":
                        reserved_positions[who] = position
                    elif name == "blank":
                        require(position == reserved_positions[who], (who, name, kind, position))


def symbols(bench):
    where = Path("symbols")
    where.mkdir()
    main = compile_all("gcc", ["""
#include <stdio.h>
#include <stdlib.h>
int value(void);
void *__real_malloc(size_t);
static int calls;
void *__wrap_malloc(size_t n) { calls++; return __real_malloc(n); }
int main(void) { void *volatile p = malloc(3); printf("%d %d\\n", calls, value()); free(p); return 0; }
"""], [], where)
    lib = where/"lib"
    lib.mkdir()
    member = compile_all("gcc", ["int value(void) { return 5; }"], ["-fPIC"], lib)
    run("ar", "rcs", "libvalue.a", *member)
    seen = {}
    for who in bench.linkers:
        out = Path(who+".out")
        out.unlink(missing_ok=True)
        bench.link(who, out, "gcc", *main, "-Wl,--wrap=malloc", "-L.", "-lvalue")
        seen[who] = observe(out.resolve())
        bench.link(who, Path(who+".so"), "gcc", "-shared", "-Wl,--whole-archive", "libvalue.a", "-Wl,--no-whole-archive",
                   "-Wl,--exclude-libs,ALL")
        require("value" not in run("nm", "-D", who+".so"), who)
    require(seen["reference"][1] == b"1 5\n" and all(v == seen["reference"] for v in seen.values()), seen)


FOLD = r"""
#include <stdio.h>
int same1(int x) { return x * 3 + 1; }
int same2(int x) { return x * 3 + 1; }
int seen1(int x) { return x * 5 + 1; }
int seen2(int x) { return x * 5 + 1; }
int main(void) {
    int (*volatile a)(int) = seen1, (*volatile b)(int) = seen2;
    printf("%d %d %d\n", same1(1), same2(2), a == b);
    return 0;
}
"""


def folding(bench):
    where = Path("fold")
    where.mkdir()
    flags = ["-O2", "-g", "-ffunction-sections", "-fno-inline", "-fno-ipa-icf", "-fPIE"]
    objects = compile_all("gcc", [FOLD], flags, where)
    (where/"cxx").mkdir()
    cxx = compile_all("g++", [CXX], flags, where/"cxx")
    for kind in ("pie", "static-pie", "static"):
        for options, fold in (([], False), (["-Wl,--icf=all"], True), (["-Wl,--icf=all,-E"], False)):
            out = Path("folded")
            out.unlink(missing_ok=True)
            bench.link("reference", out, "gcc", *KINDS[kind], *options, *objects)
            require(observe(out.resolve())[1] == b"4 7 0\n", (kind, options))
            at = {r.split()[2]: r.split()[0] for r in run("nm", "folded").splitlines() if len(r.split()) == 3}
            # A static program exports nothing.
            fold = fold or "-E" in str(options) and kind == "static"
            require((at["same1"] == at["same2"]) == fold and at["seen1"] != at["seen2"], (kind, options))
        bench.link("reference", Path("cxx1"), "g++", *KINDS[kind], *cxx)
        bench.link("reference", Path("cxx2"), "g++", *KINDS[kind], "-Wl,--icf=all", *cxx)
        require(observe("./cxx1") == observe("./cxx2") and observe("./cxx1")[0] == 0, kind)
    # Another module may replace or compare the functions that a library exports.
    (where/"library.c").write_text(FUNCTIONS)
    for hidden in ((), ("-fvisibility=hidden",)):
        run("clang", *FLAGS, "-fPIC", *hidden, "-c", where/"library.c", "-o", where/"library.o")
        bench.link("reference", Path("folded.so"), "gcc", "-shared", "-Wl,--icf=all", where/"library.o")
        at = addresses("folded.so")
        if hidden:
            # Nothing in the library takes the address of g1 or g2.
            require(all(at[a] == at[b] for a, b in [*ALWAYS, ("g1", "g2")]), at)
            require(all(at[a] != at[b] for a, b in NEVER[1:]), at)
        else:
            require(all(at[a] != at[b] for a, b in NEVER+ALWAYS), at)


def device(bench):
    """An output that is a device stays one. The name is a symbolic link, so that a wrong linker replaces only that."""
    where = Path("device")
    where.mkdir()
    (where/"main.c").write_text("int main(void) { return 0; }\n")
    run("gcc", "-c", where/"main.c", "-o", where/"main.o")
    for who in ("reference", "gnu", "lld", "bald"):
        out = where/who
        out.symlink_to("/dev/null")
        bench.link(who, out, "gcc", where/"main.o")
        require(out.is_symlink() and out.is_char_device(), who)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    bench = Bench(args.reference.resolve(strict=True), args.bald.resolve(strict=True))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        with ThreadPoolExecutor(4) as pool:
            jobs = [pool.submit(debugging, bench, args.clang), *(pool.submit(f, bench) for f in (metadata, own_note, symbols, folding, device))]
            for job in jobs:
                job.result()
    print("Lean system links passed the debugger, symbol, build ID, map, --wrap, -r, --emit-relocs and --icf tests")


if __name__ == "__main__":
    main()
