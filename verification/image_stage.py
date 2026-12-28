"""Check the layouts of Bald against `Stages.LayoutResult.Serves`.

A build with the hooks for tests writes the layout of each link to a file. The programs are those of the tests about whole
links, in every kind of output, and random ones, each with options that change the layout. Then copies of the layouts with
one change must break the condition that is about it, and no other.

`--program` of the checker compares the input sections of each layout with those that the reference selects, and tests what `ImageStageJoin` assumes
about the selection.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import tempfile

import system_link_meaning
import system_link_meaning_random
from link_reference_tools import driver_arguments, require

GNU = [[], ["-z", "lazy"], ["-z", "now"], ["-z", "separate-code"], ["-z", "noseparate-code"], ["-z", "norelro"], ["-z", "relro", "-z", "lazy"],
       ["-z", "max-page-size=65536"], ["-z", "max-page-size=2097152", "-z", "lazy"], ["-z", "execstack"], ["-z", "ibtplt", "-z", "lazy"],
       ["--build-id", "--hash-style=both"], ["-z", "pack-relative-relocs"], ["-z", "nosectionheader"], ["--no-eh-frame-hdr"], ["-z", "stack-size=1048576"],
       ["-z", "rodynamic"], ["--image-base=0x10000000"]]
LLD = [[], ["-z", "lazy"], ["--rosegment"], ["--no-rosegment"], ["-z", "separate-code"], ["-z", "separate-loadable-segments"], ["-z", "norelro"],
       ["-z", "now"], ["-z", "max-page-size=65536", "-z", "lazy"], ["--pack-dyn-relocs=relr"], ["-z", "rodynamic"]]

# Alignments beyond a page, thread-local data of all kinds, data that only the loader writes, and sections that the program walks.
SHAPES = """
#include <stdio.h>
#ifdef WIDE
__attribute__((aligned(16384))) char wide[3] = {1}; __attribute__((aligned(8192))) char blank[5]; __attribute__((aligned(8192))) const char still[5] = {4};
#endif
__thread char first = 1; __thread long zero; __attribute__((aligned(256))) __thread char far_ = 3; __attribute__((aligned(512))) __thread char tail[7];
extern int puts(const char *); int (*const table[])(const char *) = {puts, puts}; const char *const words[] = {"a", "b"};
__attribute__((section("numbers"))) int one = 1; __attribute__((section("numbers"))) int two = 2; extern int __start_numbers[], __stop_numbers[];
static void early(void) __attribute__((constructor(150))); static void early(void) { one++; }
static void late(void) __attribute__((constructor)); static void late(void) { two++; }
__attribute__((section("mixed"))) const int stays = 8; __attribute__((section("hollow"))) const int lone = 9;
static void done(void) __attribute__((destructor)); static void done(void) { zero++; }
extern FILE *stdout; FILE **from = &stdout; __attribute__((section(".jcr"), used)) static void *mark = 0;
int sum(void) { int n = 0; for (int *p = __start_numbers; p < __stop_numbers; p++) n += *p; return n+first+far_+tail[2]; }
int main(void) { table[0](words[1]); return stdout == *from && sum() == 11 ? 0 : 1; }
"""


# A second file with contents for the same sections. `mixed` and `hollow` are constant in one file and writable in the other.
OTHER = """
__attribute__((section("mixed"))) int changes = 7; __asm__(".section hollow,\\"aw\\"\\n.text");
__attribute__((section("numbers"))) int three = 3; __attribute__((section(".jcr"), used)) static void *mark = 0;
static void other(void) __attribute__((constructor(120))); static void other(void) { three--; }
__thread int more = 5; __thread short last;
"""

# The slots of functions that are bound late are all that the program can write.
BARE = """
extern int puts(const char *); extern void _exit(int); extern char _end[] __attribute__((visibility("hidden"))), _edata[] __attribute__((visibility("hidden")));
void _start(void) { puts("bare"); _exit(_end < _edata); }
"""

# A note with the alignment of the processor features, which can share a header with them.
NOTED = """
__asm__(".section .note.own,\\"a\\",@note\\n.balign 8\\n.long 4, 8, 1\\n.asciz \\"Own\\"\\n.long 1, 2\\n.text");
int main(void) { return 0; }
"""

# LLD loads a member of an archive for a library even if --as-needed drops the library, and Bald's LLD mode does so too. The reference does not.
KNOWN = {"random 17 ld.lld": "unknown file lib1.a(u6.o)"}


def cases():
    yield from system_link_meaning.cases()
    for mode, link in system_link_meaning.MODES.items():
        pic = ["-fPIC"] if mode == "shared" else []
        yield f"shapes-{mode}", {"shapes.c": SHAPES, "other.c": OTHER}, ["-O1", *pic], link
        if not mode.startswith("static"):
            yield f"bare-{mode}", {"bare.c": BARE}, ["-O1", *pic], [*link, "-nostartfiles", "-Wl,-z,lazy"]
        yield f"noted-{mode}", {"noted.c": NOTED}, ["-O1", "-fcf-protection=full", *pic], [*link, "-Wl,--build-id=none"]
        yield f"wide-{mode}", {"shapes.c": SHAPES, "other.c": OTHER}, ["-O1", "-DWIDE", *pic], link


def last(args, yes, no, default):
    """Which of two -z options comes last."""
    found = default
    for a, b in zip(args, args[1:]):
        if a == "-z" and b in (yes, no):
            found = b == yes
    return found


def checked(checker, args, dumps):
    """What the checker says about layouts that one command asks for."""
    words = ["relro" if last(args, "relro", "norelro", True) else "norelro", "now" if last(args, "now", "lazy", False) else "lazy",
             "rodynamic" if last(args, "rodynamic", "", False) else "dynamic", "code" if last(args, "execstack", "noexecstack", False) else "plain"]
    p = subprocess.run([checker, *words, *dumps], text=True, capture_output=True)
    rows = p.stdout.splitlines()
    require(p.returncode in (0, 1) and len(rows) == len(dumps), (args, p.stderr))
    return [set(filter(None, row.split(": ", 1)[1].split(", "))) for row in rows]


def damages(text):
    """Copies of a layout with one change, by the condition that has to notice it."""
    rows = [line.split("\t") for line in text.splitlines()]
    sections = [r for r in rows if r[0] == "section" and r[9] == "1" and int(r[3]) & 2 and int(r[6])]
    named = {r[2]: r for r in sections}
    headers = [r for r in rows if r[0] == "header"]
    loads = [r for r in headers if r[1] == "1"]
    pieces = [r for r in rows if r[0] == "input" and int(r[3]) & 2 and not int(r[3]) & 16 and int(r[6]) and r[2] != ".eh_frame"]
    image, code = rows[0], next(r for r in loads if int(r[2]) & 1)

    def edit(*changes, without=(), more=()):
        """The text after changes of a field by a function, without some rows and with others at its end."""
        copy = [list(r) for r in rows]
        for row, field, new in changes:
            at = next(i for i, r in enumerate(rows) if r is row)
            copy[at][field] = str(new(int(copy[at][field])) if callable(new) else new)
        copy = [c for c, r in zip(copy, rows) if not any(r is w for w in without)]
        return "\n".join("\t".join(map(str, r)) for r in [*copy, *more])+"\n"

    def head(kind):
        return next((r for r in headers if int(r[1]) == kind), None)

    def inside(load):
        return [s for s in sections if int(load[4]) <= int(s[7]) < int(load[4])+int(load[6]) and s[4] != "8"]

    first = next((s for s in inside(code) if s[7] == code[4]), None)
    if first and int(code[3]):
        yield "stored bytes", edit((first, 8, lambda n: n-1))
    page = int(code[7])
    if first and int(code[3]) >= page:
        yield "places in the file", edit((code, 3, lambda n: n-page), *((s, 8, lambda n: n-page) for s in inside(code)))
    yield "access", edit((code, 2, 4))
    loose = next((s for s in sections if int(s[7]) % 4096 and not int(s[3]) & 0x400), None)
    if loose:
        yield "alignment", edit((loose, 5, 4096))
    data = next((r for r in loads if int(r[2]) & 2 and int(r[6])), None)
    if data:
        yield "permissions", edit((data, 2, 7))
    zeros = named.get(".bss")
    if zeros and int(zeros[6]) > 1:
        yield "overlaps", edit(more=[["section", 999, ".more", 3, 8, 1, 1, zeros[7], zeros[8], 1]])
        load = next(r for r in loads if int(r[4]) <= int(zeros[7]) < int(r[4])+int(r[6]))
        stored = int(zeros[7])+1-int(load[4])
    if zeros and int(zeros[6]) > 1 and int(load[3]) == max(int(r[3]) for r in loads):
        yield "zeros", edit((load, 5, stored), (image, 3, max(int(image[3]), int(load[3])+stored)))
    if len(loads) > 1 and int(loads[1][4])-int(loads[0][4]) < 1 << 40:
        yield "pages", edit((loads[0], 6, int(loads[1][4])-int(loads[0][4])+1))
    if head(7):
        yield "thread-local block", edit((head(7), 6, lambda n: n-1))
        if image[1] != "shared":
            yield "thread-local block", edit((image, 4, lambda n: n+64))
    for kind in (2, 3, 0x6474e550, 0x6474e553):
        if head(kind):
            yield "tables with a header", edit((head(kind), 1, 0))
    if head(6):
        yield "program headers", edit((head(6), 4, lambda n: n+8))
    features = head(0x6474e553)
    if head(0x6474e552):
        # The reserved words of a `.got.plt` without entries need no protection.
        if any(s[2] != ".got.plt" for s in inside(head(0x6474e552))):
            yield "protection", edit((head(0x6474e552), 1, 0))
        if features:
            table = next(r for r in rows if r[:2] == ["table", "properties"])
            yield "repeated headers", edit(*((features, i, head(0x6474e552)[i]) for i in range(1, 8)), without=[table])
    # Without the header that contains the processor features, they fail too.
    note = next((h for h in headers if h[1] == "4" and not (features and int(h[4]) <= int(features[4]) < int(h[4])+int(h[6]))), None)
    if note:
        yield "notes", edit((note, 1, 0))
    yield "stack", edit((head(0x6474e551), 2, lambda n: n ^ 1))
    yield "stated alignment", edit((code, 7, 1))
    for name in ("_end", "_GLOBAL_OFFSET_TABLE_", "__start_numbers", "__init_array_end", "_DYNAMIC"):
        own = next((r for r in rows if r[0] == "name" and r[1] == name and int(r[2])), None)
        if own and (name != "_GLOBAL_OFFSET_TABLE_" or any(r[1] in ("callWords", "reserved") for r in rows if r[0] == "table")):
            yield "names of the linker", edit((own, 2, 1))
    # The contents of the rooms.
    texts = [p for p in pieces if p[2] == ".text"]
    if len(texts) > 1:
        yield "places in the rooms", edit((texts[-1], 8, lambda n: n+(1 << 20)))
        yield "overlaps in the rooms", edit((texts[-1], 5, 1), (texts[-1], 8, int(texts[-2][8])))
    copies = [r for r in rows if r[0] == "copy"]
    if copies:
        yield "slots and tables", edit((copies[0], 1, lambda n: 1-n))
    slots = next((r for r in rows if r[:2] == ["table", "callCode"]), None)
    if slots:
        yield "slots and tables", edit((slots, 1, "symbols"))
    if texts:
        yield "kinds of rooms", edit((texts[0], 3, lambda n: n | 1))
    for name, part in {".init_array": "constructors", ".init": "startup routines", "numbers": "section ranges", ".jcr": "startup tables"}.items():
        own = sorted((p for p in pieces if p[2] == name or p[2].startswith(name+".")), key=lambda p: int(p[8]))
        if len(own) < 2 or name == ".init_array" and own[0][2] == own[-1][2]:
            continue
        # The last piece comes first, and the others move behind it.
        rotated = [own[-1], *own[:-1]]
        if name == ".init":
            # Repacking crtn.o before crti.o can add padding and grow .init into .plt.
            # Rotate the input identities through the existing aligned slots instead.
            yield part, edit(*((piece, field, slot[field]) for piece, slot in zip(rotated, own) for field in (5, 6, 8)))
            continue
        at, moved = 0, []
        for piece in rotated:
            at = -(-at//int(piece[5]))*int(piece[5])
            moved.append((piece, 8, at))
            at += int(piece[6])
        yield part, edit(*moved, *([(named[name], 6, at)] if name in named else []))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled ImageStageMain")
    parser.add_argument("bald", type=Path, help="bald-elf, built with -p bald-elf-header-symbols --features bald-elf-header-symbols/layout-dump")
    parser.add_argument("--only", nargs="+", default=[""], help="start of the names of the cases to run")
    parser.add_argument("--random", type=int, default=150)
    parser.add_argument("--damaged", type=int, default=60, help="how many layouts to damage")
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    checker, bald, rng = args.checker.resolve(), args.bald.resolve(), random.Random(args.seed)

    def lay(folder, number, flavor, words):
        dump = folder/f"layout{number}"
        p = subprocess.run([bald, "--flavor", flavor, *words, "-o", folder/f"out{number}"], cwd=folder, text=True, capture_output=True,
                           env={**os.environ, "BALD_INTERNAL_TEST_LAYOUT_DUMP": str(dump), "BALD_CACHE": "0"})
        return (words, dump) if dump.exists() else (words, p.stderr.strip())

    def program(case):
        compiler, (name, sources, flags, extra) = case
        folder = root/f"{compiler}-{name}"
        folder.mkdir()
        driver = {"gcc": "g++", "clang": "clang++"}[compiler] if any(s.endswith(".cc") for s in sources) else compiler
        for source, text in sources.items():
            (folder/source).write_text(text)
            subprocess.run([driver, "-w", *system_link_meaning.fitted(driver, flags), "-c", source], cwd=folder, check=True)
        words = driver_arguments(driver, *(folder/(s.rsplit(".", 1)[0]+".o") for s in sources), *extra, "-o", "out")
        at = words.index("-o")
        del words[at:at+2]
        choose = random.Random(name+compiler)
        # All options for the programs with every kind of section, and some for the others.
        few = lambda options: options if name.startswith(("shapes", "wide")) else [options[0], *choose.sample(options[1:], 3)]
        return [(f"{name} {compiler} {flavor}", *lay(folder, f"{flavor}{n}", flavor, [*words, *more]))
                for flavor, options in (("ld.bfd", GNU), ("ld.lld", LLD)) for n, more in enumerate(few(options))]

    def chance(seed):
        folder = root/f"random{seed}"
        folder.mkdir()
        words = system_link_meaning_random.scenario(seed, folder)
        choose = random.Random(seed)
        flavor, options = choose.choice([("ld.bfd", GNU), ("ld.lld", LLD)])
        return [(f"random {seed} {flavor}", *lay(folder, 0, flavor, [*words, *choose.choice(options)]))]

    totals, bad, good, reasons, refused = Counter(), 0, [], Counter(), Counter()
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        root = Path(root)
        jobs = [(cc, case) for n, case in enumerate(cases()) for cc in ("gcc", "clang")
                if case[0].startswith(tuple(args.only)) and (case[0].startswith("shapes") or cc == ("gcc", "clang")[n % 2])]
        links = [row for rows in [*pool.map(program, jobs), *pool.map(chance, range(args.seed, args.seed+args.random))] for row in rows]
        made = [row for row in links if isinstance(row[2], Path)]
        for name, words, why in links:
            if isinstance(why, str):
                totals["refused by Bald"] += 1
                if not name.startswith("random"):
                    print(f"{name}: {why.splitlines()[0][:200] if why else 'no layout'}")
        for (name, words, dump), failed in zip(made, pool.map(lambda row: checked(checker, row[1], [row[2]])[0], made)):
            totals["differs" if failed else "serves"] += 1
            if failed:
                bad += 1
                print(f"{name} {' '.join(words[-4:])}: {', '.join(sorted(failed))}")
            else:
                good.append((name, words, dump))

        def compared(row):
            name, words, dump = row
            p = subprocess.run([checker, "--program", dump, "--", *(["--flavor=ld.lld"] if " ld.lld" in name else []), *words], cwd=dump.parent,
                               text=True, capture_output=True)
            return name, words, p

        for name, words, p in pool.map(compared, made):
            if name in KNOWN and p.stdout.splitlines()[:1] == [KNOWN[name]]:
                totals["known difference"] += 1
                continue
            what = "same program" if not p.returncode else "other program" if p.stdout else "refused by the reference"
            totals[what] += 1
            if p.stdout:
                bad += 1
                print(f"{name} {' '.join(words[-4:])}: {p.stdout[:1000]}")
            elif p.returncode:
                refused[p.stderr.strip()[-150:]] += 1

        def damage(row):
            name, words, dump = row
            copies = []
            original = dump.read_text()
            for n, (part, text) in enumerate(damages(original)):
                if part == "startup routines":
                    # Catch a size change even on systems with enough slack after .init.
                    require([s for s in text.splitlines() if s.startswith("section\t")] ==
                            [s for s in original.splitlines() if s.startswith("section\t")], f"{name}: startup order changed output sections")
                copies.append((part, dump.with_name(f"{dump.name}-{n}")))
                copies[-1][1].write_text(text)
            return [(name, part, failed) for (part, _), failed in zip(copies, checked(checker, words, [p for _, p in copies]))]

        for rows in pool.map(damage, rng.sample(good, min(args.damaged, len(good)))):
            for name, part, failed in rows:
                totals["refused for one reason" if failed == {part} else "wrong"] += 1
                reasons[part] += 1
                if failed != {part}:
                    bad += 1
                    print(f"{name}: a change of {part} gives {', '.join(sorted(failed)) or 'nothing'}")
    print(", ".join(f"{n} {what}" for what, n in sorted(totals.items())))
    print("damaged: "+", ".join(f"{n} {part}" for part, n in sorted(reasons.items())))
    print("refused by the reference: "+", ".join(f"{n} {why}" for why, n in refused.most_common()))
    require(not bad, f"{bad} problems")


if __name__ == "__main__":
    main()
