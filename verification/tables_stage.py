"""Check the dynamic tables in files that Bald links against `Stages.Wanted.Says`.

The programs and libraries have versions, copied variables, indirect functions and most options that change the tables. GNU ld
links the same commands, so that the statement asks for nothing that only Bald does. Then one thing at a time changes
in Bald's files. The statement has to refuse each copy for the one reason that the change has. Bits of the tables that change at random
show whether it refuses all that `Meaning.Means` refuses. The random links are those of `system_link_meaning_random.py`.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import system_link_meaning_random
from link_reference_tools import require

LIBRARY = """
.globl call_new, call_old, open_, table, counter, shared_only
.weak table_too
.type call_new,@function
.type call_old,@function
.type open_,@function
.symver call_new,call@@V2
.symver call_old,call@V1
.text
call_new: ret
.size call_new,1
call_old: ret
.size call_old,1
open_: ret
.size open_,1
.globl shared_only
.type shared_only,@function
shared_only: ret
.data
.balign 16
.type table,@object
.type table_too,@object
.size table,16
.size table_too,16
table: table_too: .quad 1, 2
.section .tdata,"awT",@progbits
.type counter,@object
.size counter,4
counter: .long 7
.section .note.GNU-stack,"",@progbits
"""
OWN = """
.globl plain, guarded, local_one, words, zeros, own_thread, call_through, fixed_one
.weak soft
.protected guarded
.hidden local_one
.type plain,@function
.type guarded,@function
.text
plain: ret
.size plain,1
guarded: ret
.size guarded,1
local_one: ret
soft: ret
.size soft,1
.type soft,@function
.type call_through,@function
call_through: call call@PLT
call shared_only@PLT
movq counter@gottpoff(%rip),%rax
movq missing_one@GOTPCREL(%rip),%rax
ret
.size call_through,.-call_through
.weak missing_one
fixed_one = 0x1234
.data
.balign 8
.type words,@object
.size words,16
words: .quad plain, words
.bss
.balign 32
.type zeros,@object
.size zeros,64
zeros: .zero 64
.comm shared_words,24,8
.section .tdata,"awT",@progbits
.type own_thread,@object
.size own_thread,4
own_thread: .long 3
.section .init_array,"aw",@init_array
.balign 8
.quad plain
.section .note.GNU-stack,"",@progbits
"""
INDIRECT = """
.globl chosen, twice
.type chosen,@gnu_indirect_function
.text
last: ret
chosen: leaq last(%rip),%rax
ret
.size chosen,.-chosen
.type twice,@function
twice: call chosen@PLT
ret
.size twice,.-twice
.section .note.GNU-stack,"",@progbits
"""
VERSIONED = """
.globl plain_v1, plain_v2, hidden_one
.type plain_v1,@function
.type plain_v2,@function
.symver plain_v1,plain_x@V1
.symver plain_v2,plain_x@@V2
.text
plain_v1: ret
plain_v2: ret
.section .note.GNU-stack,"",@progbits
"""
START = """
.globl _start
.type _start,@function
_start: call call_through@PLT
%s
ret
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"""
# Only a program at a fixed address needs a copy of a library's variable, and the address of a function for all files.
COPIES = "movl table(%rip),%eax\nmovl $shared_only,%eax\n"
SCRIPT = "V1 { global: plain; plain_x; local: local_*; };\nV2 { global: guarded; soft; plain_x; } V1;\nV3 { global: nothing_here; } V2;\n"
LOADER = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]


def prepare(folder):
    def assemble(name, text):
        (folder/f"{name}.s").write_text(text)
        subprocess.run(["as", f"{name}.s", "-o", f"{name}.o"], cwd=folder, check=True)
    for name, text in {"library": LIBRARY, "own": OWN, "versioned": VERSIONED, "indirect": INDIRECT, "start": START % "", "copies": START % COPIES}.items():
        assemble(name, text)
    (folder/"library.map").write_text("V1 { global: table; table_too; };\nV2 { global: call; } V1;\n")
    (folder/"script.map").write_text(SCRIPT)
    (folder/"list").write_text("{ plain; words; };\n")
    subprocess.run(["ld.bfd", "-shared", "-soname", "libprovider.so.1", "--version-script=library.map", "library.o", "-o", "libprovider.so"], cwd=folder, check=True)
    (folder/"empty.s").write_text(".globl nothing\n.data\nnothing: .quad 0\n")
    subprocess.run(["as", "empty.s", "-o", "empty.o"], cwd=folder, check=True)
    subprocess.run(["ld.bfd", "-shared", "-soname", "libspare.so", "empty.o", "-o", "libspare.so"], cwd=folder, check=True)


def cases():
    """A name and the arguments of the linker."""
    shared, pie, program = ["-shared"], ["-pie", *LOADER], LOADER
    own, exports = ["own.o", "indirect.o", "libprovider.so"], ["--export-dynamic"]
    # GNU ld and Bald let another file replace an indirect function here, and the reference doesn't.
    direct = ["own.o", "libprovider.so"]
    yield "library", [*shared, *own]
    yield "library-versions", [*shared, "--version-script=script.map", "-soname", "libown.so.3", "versioned.o", *own]
    yield "library-sysv", [*shared, "--hash-style=sysv", *own]
    yield "library-gnu", [*shared, "--hash-style=gnu", "--version-script=script.map", "versioned.o", *own]
    yield "library-both", [*shared, "--hash-style=both", *own, "libspare.so"]
    yield "library-symbolic", [*shared, "-Bsymbolic", "-z", "now", *own]
    yield "library-functions", [*shared, "-Bsymbolic-functions", *direct]
    yield "library-list", [*shared, "--dynamic-list=list", *direct]
    yield "library-flags", [*shared, "-z", "origin", "-z", "nodelete", "-z", "nodlopen", "-z", "initfirst", "-rpath", "$ORIGIN/x:/y", *own]
    yield "library-names", [*shared, "-F", "libfilter.so", "-f", "libaux.so", "-rpath", "/old", "--disable-new-dtags", *own]
    # GNU ld leaves DT_FLAGS out here.
    yield "library-old-flags", [*shared, "-z", "origin", "-z", "now", "-Bsymbolic", "-rpath", "$ORIGIN", "--disable-new-dtags", *own]
    yield "library-lone", [*shared, "-z", "unique", *own]
    yield "library-packed", [*shared, "-z", "pack-relative-relocs", *own]
    yield "library-alone", [*shared, "-init", "plain", "-fini", "soft", "versioned.o", "--version-script=script.map", "own.o", "--unresolved-symbols=ignore-all"]
    yield "pie", [*pie, "start.o", *own]
    yield "pie-exports", [*pie, *exports, "-z", "now", "start.o", *own]
    # GNU ld leaves the first two out of a program, and DT_FLAGS here.
    yield "pie-old-flags", [*pie, "-z", "initfirst", "-z", "nodelete", "-z", "origin", "--disable-new-dtags", "start.o", *own]
    yield "pie-needed", [*pie, "--as-needed", "start.o", *own, "libspare.so"]
    yield "pie-versions", [*pie, *exports, "--version-script=script.map", "start.o", "versioned.o", *own]
    yield "pie-names", [*pie, "--export-dynamic-symbol=plain", "-rpath", "/a:/b", "start.o", *own]
    yield "pie-sysv", [*pie, *exports, "--hash-style=sysv", "start.o", *own]
    yield "program", [*program, "copies.o", *own]
    yield "program-exports", [*program, *exports, "--hash-style=gnu", "copies.o", *own]
    yield "program-list", [*program, "--dynamic-list=list", "--hash-style=both", "copies.o", *own]
    yield "program-unmoved", [*program, "-z", "norelro", "-z", "now", "copies.o", *own]


class File:
    """The parts of a file that the dynamic section leads to."""

    def __init__(self, data):
        self.data = data
        start, = struct.unpack_from("<Q", data, 32)
        count, = struct.unpack_from("<H", data, 56)
        self.heads = [struct.unpack_from("<IIQQQQQQ", data, start+56*i) for i in range(count)]
        at, size = next((h[2], h[5]) for h in self.heads if h[0] == 2)
        self.tags = []
        for place in range(at, at+size, 16):
            tag, value = struct.unpack_from("<QQ", data, place)
            self.tags.append((place, tag, value))
            if tag == 0:
                break
        self.spare = at+size-self.tags[-1][0] >= 32
        self.names = self.at(self.value(5))
        table = self.at(self.value(6))
        # The tables come before the strings or after them, and hash tables say how many symbols there are.
        rows = [struct.unpack_from("<IIQQQQIIQQ", data, struct.unpack_from("<Q", data, 40)[0]+64*i) for i in range(struct.unpack_from("<H", data, 60)[0])]
        size = next(r[5] for r in rows if r[1] == 11)
        self.symbols = [(table+24*i, *struct.unpack_from("<IBBHQQ", data, table+24*i)) for i in range(size//24)]

    def at(self, address):
        return next(address-h[3]+h[2] for h in self.heads if h[0] == 1 and h[3] <= address < h[3]+h[5])

    def value(self, tag):
        return next((v for _, t, v in self.tags if t == tag), None)

    def place(self, tag):
        return next((p for p, t, _ in self.tags if t == tag), None)

    def text(self, offset):
        return self.data[self.names+offset:self.data.index(b"\0", self.names+offset)].decode()

    def changed(self, form, at, *new):
        out = bytearray(self.data)
        struct.pack_into(form, out, at, *new)
        return bytes(out)


def damages(data):
    """Copies with one thing changed: a name, the part of the statement that has to refuse it, and the copy."""
    f = File(data)
    versions = f.value(0x6ffffff0) and f.at(f.value(0x6ffffff0))
    version = lambda i: struct.unpack_from("<H", data, versions+2*i)[0] if versions else 1
    copied = {struct.unpack_from("<Q", data, at+8)[0] >> 32 for at in range(f.at(f.value(7)), f.at(f.value(7))+f.value(8), 24)
              if struct.unpack_from("<I", data, at+8)[0] == 5} if f.value(7) else set()
    places = {f.symbols[i][5] for i in copied}
    own = [i for i, s in enumerate(f.symbols) if i and s[4] and s[4] != 0xfff1 and s[5] not in places and f.text(s[1]) in
           ("plain", "guarded", "soft", "words", "zeros", "twice", "own_thread", "call_through")]
    for i in own[:1]+[i for i in own if f.text(f.symbols[i][1]) in ("own_thread", "guarded")]:
        at, name, info, other, place, value, size = f.symbols[i]
        yield "export with another value", "exports", f.changed("<Q", at+8, value+1)
        yield "export with another size", "exports", f.changed("<Q", at+16, size+1)
        yield "export with another binding", "exports", f.changed("B", at+4, info ^ 0x30)
        yield "export with another kind", "exports", f.changed("B", at+4, info & 0xf0)
        yield "export with another visibility", "exports", f.changed("B", at+5, other ^ 3)
        if f.heads and struct.unpack_from("<H", data, 16)[0] == 3 and info & 15 != 6:
            yield "absolute export", "exports", f.changed("<H", at+6, 0xfff1)
        if versions:
            yield "export for one version only", "exports", f.changed("<H", versions+2*i, version(i) ^ 0x8000)
            yield "export without a version" if version(i) > 1 else "local export", "exports", f.changed("<H", versions+2*i, version(i) > 1)
    for at, name, info, other, place, value, size in f.symbols:
        if f.text(name) == "fixed_one" and place == 0xfff1 and struct.unpack_from("<H", data, 16)[0] == 3:
            yield "fixed export that moves", "exports", f.changed("<H", at+6, 1)
    for i, (at, name, info, other, place, value, size) in enumerate(f.symbols):
        # GNU ld and Bald write a symbol for each version.
        if (info, place, value, size) == (17, 0xfff1, 0, 0) and versions and version(i) > 1:
            yield "version symbol with a value", "other symbols", f.changed("<Q", at+8, 1)
            yield "version symbol that moves", "other symbols", f.changed("<H", at+6, 1)
            yield "weak version symbol", "other symbols", f.changed("B", at+4, info ^ 0x30)
            yield "version symbol without its version", "other symbols", f.changed("<H", versions+2*i, 1)
            yield "hidden version symbol", "other symbols", f.changed("<H", versions+2*i, version(i) | 0x8000)
    for i in copied:
        at, name, info, other, place, value, size = f.symbols[i]
        yield "copy at another place", "copied variables", f.changed("<Q", at+8, value+8)
        yield "hidden copy", "copied variables", f.changed("B", at+5, 2)
        yield "local copy", "copied variables", f.changed("B", at+4, info & 15)
        yield "copy with another size", "copied variables", f.changed("<Q", at+16, size-1)
        if versions:
            yield "copy of another version", "copied variables", f.changed("<H", versions+2*i, 1)
            yield "copy that only references with a version find", "copied variables", f.changed("<H", versions+2*i, version(i) | 0x8000)
    for i, (at, name, info, other, place, value, size) in enumerate(f.symbols):
        # GNU ld keeps some requests that no relocation makes.
        if i and not place and f.text(name) in ("call", "missing_one", "counter"):
            yield f"{f.text(name)} with another strength", "requests", f.changed("B", at+4, info ^ 0x30)
            yield f"hidden {f.text(name)}", "requests", f.changed("B", at+5, 2)
            yield f"local {f.text(name)}", "requests", f.changed("B", at+4, info & 15)
            yield f"{f.text(name)} with an unknown binding", "requests", f.changed("B", at+4, info & 15 | 0x50)
            # A SysV table has the undefined names, too.
            yield f"{f.text(name)} with an address", "requests, hash tables" if f.value(0x6ffffef5) else "requests", f.changed("<Q", at+8, 0x1000)
            if versions and version(i) > 1:
                yield "request without a version", "requests", f.changed("<H", versions+2*i, 1)
                yield "request with the mark of a hidden version", "requests, records of versions", f.changed("<H", versions+2*i, version(i) | 0x8000)
    if f.value(4):
        first = f.at(f.value(4))
        buckets, count = struct.unpack_from("<II", data, first)
        used = next(b for b in range(buckets) if struct.unpack_from("<I", data, first+8+4*b)[0])
        yield "empty bucket", "hash tables", f.changed("<I", first+8+4*used, 0)
        yield "chain that ends early", "hash tables", next((f.changed("<I", p, 0) for p in range(first+8+4*buckets, first+8+4*(buckets+count), 4)
                                                             if struct.unpack_from("<I", data, p)[0]), f.changed("<I", first+4, count+1))
    if f.value(0x6ffffef5) and own:
        first = f.at(f.value(0x6ffffef5))
        buckets, start, bloom, _ = struct.unpack_from("<IIII", data, first)
        heads = first+16+8*bloom
        used = next(b for b in range(buckets) if struct.unpack_from("<I", data, heads+4*b)[0])
        chain = heads+4*buckets
        yield "empty GNU bucket", "hash tables", f.changed("<I", heads+4*used, 0)
        yield "wrong GNU hash", "hash tables", f.changed("<I", chain, struct.unpack_from("<I", data, chain)[0] ^ 4)
        yield "GNU chain without an end", "hash tables", f.changed("<I", chain+4*(len(f.symbols)-start-1),
                                                                   struct.unpack_from("<I", data, chain+4*(len(f.symbols)-start-1))[0] ^ 1)
        yield "GNU filter that stops a name", "hash tables", f.changed(f"<{bloom}Q", first+16, *[0]*bloom)
    if f.value(0x6ffffffe):
        need = f.at(f.value(0x6ffffffe))
        library, aux = struct.unpack_from("<II", data, need+4)
        flags, = struct.unpack_from("<H", data, need+aux+4)
        yield "strong version that may be missing", "needed versions", f.changed("<H", need+aux+4, flags | 2)
        while step := struct.unpack_from("<I", data, need+12)[0]:
            need += step
        yield "needed versions that go on", "records of versions", f.changed("<I", need+12, 16)
    yield "symbol 0 that is not local", "records of versions", f.changed("B", f.symbols[0][0]+4, 0x10)
    if f.spare:
        yield "a tag without a meaning", "known tags", f.changed("<QQ", f.tags[-1][0], 0x6ffffdf8, 0)
    if f.value(0x6ffffdf4):
        yield "flag 0x1 for all namespaces", "known tags", f.changed("<Q", f.place(0x6ffffdf4)+8, 0)
    if f.value(0x6ffffffd):
        # No symbol has the last version.
        yield "one version too few", "other symbols, defined versions, records of versions", f.changed("<Q", f.place(0x6ffffffd)+8, f.value(0x6ffffffd)-1)
    end = f.value(10)
    yield "strings without an end", "strings", f.changed("<Q", f.place(10)+8, end-1)
    needed = [(p, v) for p, t, v in f.tags if t == 1]
    if needed:
        yield "one library too few", "needed libraries", f.changed("<QQ", needed[-1][0], 0x6ffffffa, 0)
    if len(needed) == 2:
        yield "libraries in another order", "needed libraries", File(f.changed("<Q", needed[0][0]+8, needed[1][1])).changed("<Q", needed[1][0]+8, needed[0][1])
    for tag, part in {14: "own name", 15: "search paths", 29: "search paths", 0x7fffffff: "other names", 0x7ffffffd: "other names"}.items():
        if f.value(tag):
            yield f"another string for tag {tag:#x}", part, f.changed("<Q", f.place(tag)+8, f.value(tag)+1)
    if f.value(29):
        yield "search path of the older kind", "search paths", f.changed("<Q", f.place(29), 15)
    if f.value(30) is not None:
        # A program is the first place where the loader looks anyway, so the search order changes nothing there.
        library = data[16] == 3 and not (f.value(0x6ffffffb) or 0) & 0x08000000
        for bit, part in {8: "binding time", **({2: "search order"} if library else {}), 1: "flags"}.items():
            # Other tags can say the same.
            if not (bit == 1 and f.value(30) & 1 or bit == 8 and (f.value(24) is not None or (f.value(0x6ffffffb) or 0) & 1) or bit == 2 and f.value(16) is not None):
                yield f"flag {bit}", part, f.changed("<Q", f.place(30)+8, f.value(30) ^ bit)
    if f.value(0x6ffffffb):
        for bit in (0x8, 0x40, 0x20, 0x80):
            # Only the last matters for a program.
            if f.value(21) is None or bit == 0x80:
                yield f"flag {bit:#x} of the second kind", "flags", f.changed("<Q", f.place(0x6ffffffb)+8, f.value(0x6ffffffb) ^ bit)
    for tag in (2, 3, 7, 8, 12, 13, 20, 23, 25, 27, 35, 36):
        if f.value(tag) is not None:
            yield f"another value for tag {tag}", "places of other tables", f.changed("<Q", f.place(tag)+8, f.value(tag)+24)
            if tag in (7, 12, 25):
                yield f"no tag {tag}", "places of other tables", f.changed("<QQ", f.place(tag), 0x6ffffffa, 0)
    if f.spare:
        yield "a table of relocations without addends", "known tags", f.changed("<QQ", f.tags[-1][0], 17, 0x1000)
    if f.value(0x6ffffff9):
        yield "too many relative relocations", "places of other tables", f.changed("<Q", f.place(0x6ffffff9)+8, f.value(0x6ffffff9)+1)


def judge(checker, folder, args, paths, *more):
    p = subprocess.run([checker, *more, *paths, "--", *args], cwd=folder, text=True, capture_output=True, timeout=300)
    return p.returncode, p.stdout.splitlines(), p.stderr.strip()


def fixed(job):
    """One command of `cases`, with GNU ld and Bald, and the damaged copies of Bald's file."""
    checker, bald, root, flips, (name, args) = job
    out = []
    for label, linker in {"gnu": ["ld.bfd"], "bald": [bald, "--flavor", "ld.bfd"]}.items():
        path = root/f"{name}-{label}"
        p = subprocess.run([*linker, *args, "-o", path], cwd=root, text=True, capture_output=True)
        if p.returncode:
            out.append((name, label, "refused: "+p.stderr.strip()[:300], True))
            continue
        expected, copies = {}, []
        if label == "bald":
            for number, (what, part, data) in enumerate(damages(path.read_bytes())):
                copy = root/f"{name}-damaged-{number}"
                copy.write_bytes(data)
                copies.append(copy)
                expected[str(copy)] = (what, part)
        code, rows, error = judge(checker, root, args, [path, *copies], *(["--flips", "1", str(flips)] if label == "bald" else []))
        if not rows or code == 2:
            out.append((name, label, error[:300], True))
            continue
        out.append((name, label, rows[0].replace(str(root)+"/", ""), not rows[0].startswith("says")))
        if copies and len(rows) != len(copies)+2+sum(r.startswith("missed") for r in rows):
            out.append((name, label, f"{len(rows)} answers for {len(copies)} copies {error[:200]}", True))
        for row in rows[1:]:
            if row.startswith(("missed", "flips")):
                out.append((name, label, row, row.startswith("missed")))
                continue
            path_, answer = row.split(" ", 1)[1].split(": ", 1)
            what, part = expected[path_]
            ours, theirs = answer.split(" | ")
            out.append((name, label, f"{what}: {ours} (the claim: {theirs})" if ours != part else f"{what} -- {theirs}", ours != part))
    return out


def random_link(job):
    """A random command with Bald's file, and copies of it with changed bits."""
    checker, bald, root, flips, seed = job
    folder = root/f"random{seed}"
    folder.mkdir()
    args = system_link_meaning_random.scenario(seed, folder)
    p = subprocess.run([bald, "--flavor", "ld.bfd", *args, "-o", "bald"], cwd=folder, text=True, capture_output=True)
    if p.returncode:
        shutil.rmtree(folder)
        return "refused", []
    code, rows, error = judge(checker, folder, args, ["bald"], "--flips", str(seed+1), str(flips))
    shutil.rmtree(folder)
    if code == 3 or code == 2:
        return "outside" if code == 3 else "refused by the reference", []
    if rows[0].startswith("unknown"):
        # The reference selects something else, which `system_link_meaning_random.py` reports.
        return "with other definitions", []
    bad = [r for r in rows if not r.startswith(("says", "without", "flips"))]
    return rows[0].split(" ")[0], [f"{seed} {' '.join(args)}", *bad] if bad or code else []


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled TablesStageMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the fixed cases")
    parser.add_argument("--flips", type=int, default=100, help="how many bits to change in each file")
    parser.add_argument("--random", type=int, default=100)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    checker, bald, bad, totals = args.checker.resolve(), args.bald.resolve(), 0, Counter()
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        root = Path(root)
        prepare(root)
        chosen = [c for c in cases() if c[0].startswith(tuple(args.only))]
        for rows in pool.map(fixed, [(checker, bald, root, args.flips, c) for c in chosen]):
            for name, label, text, wrong in rows:
                bad += wrong
                totals["wrong" if wrong else "as expected"] += 1
                if wrong or args.verbose:
                    print(f"{'WRONG ' if wrong else ''}{name} {label}: {text}", flush=True)
        for verdict, problems in pool.map(random_link, [(checker, bald, root, args.flips, s) for s in range(args.seed, args.seed+args.random)]):
            totals["random: "+verdict] += 1
            bad += bool(problems)
            if problems:
                print(*problems, sep="\n    ", flush=True)
    print(", ".join(f"{n} {k}" for k, n in sorted(totals.items())))
    require(not bad, f"{bad} problems")


if __name__ == "__main__":
    main()
