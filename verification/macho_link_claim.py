#!/usr/bin/env python3
"""Check the claim about whole Mach-O links on random programs.

Files define, use and override a few names, partly weak, tentative, hidden or thread-local, in C and C++, loose, in archives
and in a dylib. Bald and the Lean linker must agree on whether a link succeeds, and every image of theirs and LLD's must be right
for the command (`MachoLinkClaimMain`). Images with one thing changed must not be. An argument sets how
many random links there are.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

import macho_link_programs as corpus

LEAN = Path(os.environ["LEAN_PATH"]).resolve()
CLAIM, REPLAY = LEAN / "MachoLinkClaimMain", LEAN / "MachoLinkMeaningReplay"
BALD = Path(os.environ["BALD_DIR"], "ld64.lld").resolve()
LINKERS = {"bald": Path(os.environ["BALD_DIR"], "ld64.lld").absolute(), "lean": LEAN / "MachoLinkMain",
           "lld": Path(os.environ["LLD_DIR"], "ld64.lld").absolute()}
SDK = corpus.SOURCES / "sdk"
NAMES = ("f", "g", "h", "k")
ERRORS = []
# What LLD does otherwise, by what the checker or LLD says.
LLD = {
    "gives a function that follows an empty __text no unwind record (LLD #216154)": r"with encoding 0 from",
    "does not say in the flags that an image passes on weak definitions": "the flags do not mention weak definitions",
    "cannot look for a thread-local variable at run time": r"relocation requires that symbol _slot be thread-local",
    "does not know -stack_size": "wrong entry point",
    "cannot rename a symbol of another image": "support aliasing to symbols",
    "hides an alias with its target": "_other is not exported",
    "passes on names that it should look up at run time": "a re-export from no library",
    "lets programs and bundles pass on names of libraries": "ExportTarget.reexport .* is not none",
    "exports tentative definitions against the command": r'the export \{ name := "_value"',
    "does not say that tentative storage replaces a library's weak definition": "_value replaces a weak definition",
    "aligns a function only as far as its place in the object is aligned": "misplaced",
}


def run(*args, **options):
    return subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **options)


def must(*args, **options):
    r = run(*args, **options)
    if r.returncode:
        sys.exit(f"{' '.join(map(str, args))}: {r.stdout}")
    return r.stdout


def unit(rnd, i, many):
    """A file. `many` makes strong definitions of the same names likely."""
    out = ["int printf(const char *, ...);"]
    own = [n for n in NAMES if rnd.random() < 0.35]
    for n in NAMES:
        weak = "__attribute__((weak_import)) " if n not in own and rnd.random() < 0.2 else ""
        out.append(f"{weak}int {n}(int);")
    for n in own:
        marks = ["weak"] if rnd.random() > many else []
        marks += ['visibility("hidden")'] if rnd.random() < 0.15 else []
        other = rnd.choice([x for x in NAMES if x != n])
        body = f"{other}(x) + " if rnd.random() < 0.6 else ""
        out.append(f"__attribute__(({','.join(marks) or 'noinline'})) int {n}(int x) {{ return {body}{i * 10}; }}")
    uses = []
    for n in NAMES:
        if rnd.random() < 0.6:
            use = rnd.choice((f'printf("%d", {n}(3));', f'{{ int (*volatile p)(int) = {n}; printf("%d", p != 0); }}',
                              f'{{ static int (*const table[])(int) = {{ {n}, {n} }}; printf("%d", table[x & 1](x)); }}'))
            out.append(f"void use_{n}_{i}(int x) {{ {use} }}")
            uses.append(f"use_{n}_{i}")
    kind = rnd.random()
    if kind < 0.2:
        out.append(f"__attribute__((weak)) int value = {i + 7};")
    elif kind < 0.4:
        out.append(f"__attribute__((common)) int value{rnd.choice(('', '[4]'))};")
    elif kind < 0.7:
        out.append(f'extern int value; void use_value_{i}(void) {{ printf("%d", value); }} int *point_{i} = &value;')
        uses.append(f"use_value_{i}")
    kind = rnd.random()
    if kind < 0.3:
        out.append(f"__attribute__((weak)) _Thread_local long slot = {rnd.choice((0, i + 3))};")
    elif kind < 0.55:
        out.append(f"extern _Thread_local long slot; static _Thread_local char own{rnd.choice(('', ' = 2'))}; "
                   f'void use_slot_{i}(void) {{ printf("%ld %d", slot++, own++); }}')
        uses.append(f"use_slot_{i}")
    if rnd.random() < 0.3:
        out.append(f'__attribute__((constructor)) static void begin(void) {{ printf("{i}"); }}')
    if rnd.random() < 0.2:
        out.append(f'__attribute__((destructor)) static void end(void) {{ printf("{i}"); }}')
    if rnd.random() < 0.3:
        out.append(f"static const char *const words[] = {{\"one\", \"two {i % 2}\", \"one\"}}; double half(int); "
                   f"const char *word_{i}(int k) {{ return words[k % 3]; }} double number_{i}(double x) {{ return x * 0.3 + {i % 3}.7; }}")
    if rnd.random() < 0.15:
        out.append(f'__attribute__((section("__DATA,__list"), used)) static int listed_{i} = {i};')
    if rnd.random() < 0.2:
        out.append(f"static int quiet_{i}(int x) {{ return x * 77; }} int (*volatile kept_{i})(int) = quiet_{i};")
    if rnd.random() < 0.3:
        out = [line.replace("_Thread_local", "__thread").replace("((common))", "((weak))") for line in out]
        out = ['extern "C" {', *out, "}", f"inline __attribute__((noinline)) int same(int x) {{ return x + {i}; }}",
               "struct Guard { int n; ~Guard(); };", f"inline Guard::~Guard() {{ printf(\"%d\", n); }}",
               f'extern "C" void use_same_{i}(int x) {{ Guard g{{x}}; f(same(x)); }}']
        return "cc", out, [*uses, f"use_same_{i}"]
    return "c", out, uses


def command(work, seed):
    """Write files, and return the arguments that link them, for each linker."""
    rnd = random.Random(seed)
    arch, minimum = rnd.choice(("arm64", "x86_64")), rnd.choice(("11.0", "13.0"))
    level, many = rnd.choice(("-O0", "-O1", "-O2")), rnd.choice((0.05, 0.05, 0.3))
    units, count = [], rnd.randint(2, 6)
    for i in range(count):
        suffix, source, uses = unit(rnd, i, many)
        path = work / f"u{i}.{suffix}"
        path.write_text("\n".join(source) + "\n")
        units.append((path, uses))
    main = work / "main.c"
    used = [u for _, uses in units for u in uses if rnd.random() < 0.7]
    main.write_text("\n".join([*(f"void {u}(int);" for u in used), "int main(void) {", *(f"{u}(2);" for u in used), "return 0; }"]))
    must("clang", f"--target={arch}-apple-macos{minimum}", "-w", level, "-c", *(p for p, _ in units), main, cwd=work)
    objects = [p.with_suffix(".o").name for p, _ in units]
    rnd.shuffle(objects)
    base = ["-arch", arch, "-platform_version", "macos", minimum, minimum, "-syslibroot", SDK]
    items, dylib = [], []
    if rnd.random() < 0.4:
        dylib, objects = objects[:1], objects[1:]
    while objects:
        n = rnd.choice((1, 1, 2, 3))
        some, objects = objects[:n], objects[n:]
        how = rnd.choice(("plain", "plain", "archive", "force"))
        if how == "plain":
            items += some
        else:
            archive = f"lib{len(items)}.a"
            must("llvm-ar", "rcs", archive, *some, cwd=work)
            items += [archive] if how == "archive" else ["-force_load", archive]
    asked = rnd.sample([f"_use_{n}_{i}" for n in (*NAMES, "value", "same") for i in range(6)], 3)
    options = [o for group, p in [
        (["-dead_strip"], .4), (["-x"], .2), (["-S"], .2), (["-dead_strip_dylibs"], .1), (["-no_fixup_chains"], .2), (["-fixup_chains"], .1),
        (["-headerpad", "0x100"], .1), (["-rpath", "@loader_path/x"], .2), (["-u", "_" + rnd.choice(NAMES)], .15),
        (["-U", "_f"], .1), (["-undefined", "dynamic_lookup"], .7), (["-all_load"], .1), (["-no_adhoc_codesign"], .1), (["-adhoc_codesign"], .1),
    ] if rnd.random() < p for o in group]
    kind = rnd.random()
    if kind < 0.45:
        options += [*(["-export_dynamic"] if rnd.random() < 0.2 else []), *(["-stack_size", "0x100000"] if rnd.random() < 0.2 else [])]
        items.insert(rnd.randint(0, len(items)), "main.o")
    elif kind < 0.85:
        options += ["-dylib", "-install_name", "@rpath/out", "-current_version", "3.2", "-compatibility_version", "1.1",
                    *(["-mark_dead_strippable_dylib"] if rnd.random() < 0.1 else [])]
    else:
        options += ["-bundle"]
    how = rnd.random()
    if how < 0.15:
        options += [o for n in rnd.sample(NAMES, 2) for o in ("-unexported_symbol", f"_{n}")]
    elif how < 0.3:
        options += [o for n in ("_use_*", *rnd.sample([f"_{n}" for n in NAMES], 1)) for o in ("-exported_symbol", n)]
    if rnd.random() < 0.1:
        options += ["-alias", "_" + rnd.choice(NAMES), "_other"]
    link = [*base, *items, *(["liblib.dylib"] if dylib else []), *options, "-lSystem"]
    before = [*base, *dylib, "-dylib", "-undefined", "dynamic_lookup", "-install_name", "@rpath/liblib.dylib", "-lSystem"] if dylib else None
    return before, link


def verdict(image, args, cwd, linker="bald"):
    r = run(CLAIM, *(["--lld"] if linker != "bald" else []), image, *args, cwd=cwd)
    return "right" if r.stdout.strip() == "right" else f"wrong: {r.stdout.strip()}"


def one(item):
    root, seed = item
    work = root / str(seed)
    work.mkdir()
    before, args = command(work, seed)
    results = {}
    if before:
        must(LINKERS["bald"], *before, "-o", "liblib.dylib", cwd=work)
    for name, linker in LINKERS.items():
        out = work / name
        out.mkdir()
        made = run(linker, *args, "-o", f"{name}/out", cwd=work)
        results[name] = verdict(f"{name}/out", [*args, "-o", f"{name}/out"], work, name) if made.returncode == 0 else "refused"
        if results[name] == "refused":
            results[name + " says"] = made.stdout[:300]
    says = results["lld"] + results.get("lld says", "")
    known = next((what for what, why in LLD.items() if re.search(why, says)), None)
    # An alias of a name that nothing defines is an error for the Lean linker only. For tentative storage, only Bald loads archive
    # members that define the name as data, which here can need the C++ library.
    # Bald looks for names that -alias renames before it reads the files. Then an archive's weak definition can win, and what only
    # another one needs may be undefined.
    first = "-alias" in args and results["bald"] == "right" and all("undefined symbol" in results.get(f"{n} says", "") for n in ("lean", "lld"))
    better = results["lean"] == "right" and "undefined symbol: ___gxx_personality_v0" in results.get("bald says", "")
    fine = results["bald"] == results["lean"] or better or results["bald"] == "right" and "referenced by -alias" in results["lean says"]
    if first:
        shutil.rmtree(work)
        return "right", known
    if not fine or results["bald"].startswith("wrong") or not known and not better and results["lld"] != results["bald"]:
        ERRORS.append(f"seed {seed}: {results}")
    else:
        shutil.rmtree(work)
    return results["bald"].split(":")[0], known


# Changes that nobody needs to notice: in padding, spare fields and flags of tables, records of unwinding that a compact one replaces,
# and what dyld overwrites in cells, constants and descriptors of thread-local variables. The helper code of LLD's lazy
# binding is not checked. Bald and the Lean linker have none.
QUIET = re.compile(r"header |.* padding |names |symbols |function starts |indirect symbols |__TEXT,__(unwind_info|eh_frame) "
                   r"|(chained fixups|(weak |lazy )?bind|rebase|exports) |__DATA(_CONST)?,__(got|thread_ptrs|const|thread_vars) ")
SOURCE = """
int printf(const char *, ...);
extern int far[]; static int seen[4] = {1, 2}; const char *word = "text"; int tentative;
__attribute__((noinline)) int one(int x) { return x + 1; } __attribute__((noinline)) int two(int x) { return x + 2; }
__attribute__((weak)) int three(int x) { return x * 3; } int (*const table[])(int) = {one, two, three};
static _Thread_local int own = 5; __attribute__((constructor)) static void begin(void) { own = 6; }
int main(int n, char **v) { seen[n & 3]++; printf("%s %d", word, tentative++); return table[n & 1](n) + two(n) + three(own) + seen[1]; }
"""


def damage(work):
    """Images that dyld accepts, but that are not what the command says."""
    (work / "main.c").write_text(SOURCE)
    (work / "other.c").write_text('int puts(const char *); int other(void) { return puts("other"); }')
    (work / "early.c").write_text("""int puts(const char *); __attribute__((constructor, weak)) void early(void) { puts("early"); }
__attribute__((constructor)) static void late(void) { puts("late"); } int main(void) { return 0; }""")
    (work / "soft.c").write_text("int other(void) { return 1; } __attribute__((weak)) int main(void) { return 0; }")
    (work / "far.c").write_text("int main(void) { return 0; }")
    (work / "quiet.c").write_text("int other(void) { return 1; }")
    (work / "number.c").write_text(r'__asm__(".globl _number\n.weak_definition _number\n_number = 5"); __attribute__((visibility("hidden"))) int hidden(void) { return 1; } int main(void) { return 0; }')
    for arch, minimum in (("arm64", "13.0"), ("x86_64", "13.0"), ("arm64", "11.0"), ("x86_64", "11.0")):
        where = work / f"{arch}-{minimum}"
        where.mkdir()
        must("clang", f"--target={arch}-apple-macos{minimum}", "-w", "-O1", "-c", *(work / f"{n}.c" for n in ("main", "other", "early", "number", "soft", "far", "quiet")), cwd=where)
        base = ["-arch", arch, "-platform_version", "macos", minimum, minimum, "-syslibroot", SDK, "main.o", "-lSystem"]
        must(LINKERS["lld"], *base[:-2], "far.o", "-lSystem", "-dylib", "-install_name", "@rpath/libfar.dylib", "-o", "libfar.dylib", cwd=where)
        for name, linker in LINKERS.items():
            args = [*base, "-no_adhoc_codesign", "-o", name]
            must(linker, *args, cwd=where)
            # The same image, but another command.
            for more, why in ((["-dylib"], "wrong file type"), (["-rpath", "@loader_path"], "wrong run paths"),
                              (["-exported_symbol", "_main"], "does not lead to .*_three"), (["-e", "_one"], "wrong entry point"),
                              (["-u", "_nothing"], "asks for it|undefined|is missing|right"), (["-adhoc_codesign"], "signature"),
                              (["-stack_size", "0x100000"], "wrong entry point")):
                if not re.search(why, found := verdict(name, [*args, *more], where)):
                    ERRORS.append(f"{arch}, {name} with {more}: expected {why}, got {found}")
            # An import that dyld cannot do without, for code that is not in the command.
            must(linker, *args, "other.o", cwd=where)
            if not re.search('"_puts" .* nothing uses it', found := verdict(name, args, where)):
                ERRORS.append(f"{arch}, {name} with another object: {found}")
            # LLD always runs its own weak constructor if __init_offsets lists it, and exports a number as if it were an address.
            # A hidden definition can't be exported, so it need not stay.
            for source, lld in (("early", "right" if minimum == "11.0" else "initializers run in another way"),
                                ("number", "symbol _number is not exported at 5")):
                weak = [f"{source}.o" if a == "main.o" else a for a in args]
                if source == "number":
                    weak += ["-dead_strip", "-exported_symbol", "_hidden", "-exported_symbol", "_number"]
                must(linker, *weak, cwd=where)
                if (lld if name == "lld" else "right") not in (found := verdict(name, weak, where)):
                    ERRORS.append(f"{arch} {minimum}, {name} with a weak {source}: {found}")
            # A program can start at a weak function of its own, or at one in a library, even if nothing else uses it.
            for start in (["soft.o"], ["quiet.o", "libfar.dylib"]):
                starts = [*base[:-2], *start, "-lSystem", "-o", name]
                must(linker, *starts, cwd=where)
                for more, why in (([], "^right"), (["-e", "_other"], "wrong entry point|nothing uses it")):
                    if not re.search(why, found := verdict(name, [*starts, *more], where)):
                        ERRORS.append(f"{arch} {minimum}, {name} with {start} and {more}: {found}")
            must(linker, *args, cwd=where)
            *missed, last = must(REPLAY, 1200, name, *args, cwd=where).splitlines()
            if loud := [line for line in missed if not QUIET.match(line) and (name != "lld" or "__stub_helper" not in line)]:
                ERRORS.append(f"{arch} {minimum}, {name}: nobody notices {loud}")
            noticed = int(last.split()[0])
            if noticed < 300:
                ERRORS.append(f"{arch} {minimum}, {name}: {last}")
            print(f"{arch} {minimum} {name}: {last}")


FUNCTIONS = "".join(f"__attribute__((noinline{more})) {kind} int {name}(int x) {{ __asm__(\"\"); return x * 7 + 3; }}\n" for kind, name, more in (
    ("static", "one", ""), ("static", "two", ""), ("", "three", ',visibility("hidden")'), ("", "four", ""), ("", "five", "")))


def folding(work):
    """Functions that do the same may share an address if nobody can tell, or if they are Swift's, and otherwise not."""
    for arch in "arm64", "x86_64":
        for kind, compared, swift in ("called", False, False), ("compared", True, False), ("swift", True, True):
            where = work / f"fold-{arch}-{kind}"
            where.mkdir()
            names = "".join(f'extern int {name}(int) __asm__("_$s4main{name}");\n' for name in ("one", "two", "three")) if swift else ""
            (where / "main.c").write_text(names.replace("extern", "static", 2) + FUNCTIONS + (
                "int (*volatile p)(int) = one; int (*volatile q)(int) = three;\n" if compared else "int (*volatile p)(int);\n") +
                f"int main(int n, char **v) {{ return one(n) + two(n) + three(n) + four(n) + five(n){' + (two == p)' * compared}; }}")
            must("clang", f"--target={arch}-apple-macos13.0", "-O1", "-c", "main.c", cwd=where)
            args = ["-arch", arch, "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "main.o", "-lSystem", "-o", "out"]
            for more, why in (["-O2"], "^right"), (["--icf=all"], "_(\\$s4main)?three.*_four.* overlap"):
                must(LINKERS["bald"], *args, *more, cwd=where)
                addresses = len({line.split()[0] for line in must("llvm-nm", "out", cwd=where).splitlines()
                                 if re.search("(one|two|three|four|five)$", line)})
                folds = not compared or swift or more != ["-O2"]
                if not re.search(why, found := verdict("out", args, where)) or (addresses < 5) != folds:
                    ERRORS.append(f"{arch}, functions {kind}, {more}: {addresses} addresses, {found}")


CATCHES = """
extern "C" int puts(const char *); __attribute__((noinline)) void may(int x) { if (x > 3) throw x; }
static __attribute__((noinline)) int one(int x) { try { may(x); } catch (int y) { return y; } return 1; }
static __attribute__((noinline)) int two(int x) { try { may(x); } catch (int y) { return y; } return 1; }
int main(int n, char **) { return one(n) + two(n); }
"""
# Swift aligns all strings of a file together. Equal ones can come from a file that doesn't.
STRINGS = """
.section __TEXT,__cstring,cstring_literals
.p2align 4
l_a: .asciz "a string that takes up more room than sixteen"
l_b: .asciz ""
.section __DATA,__data
.p2align 3
.globl _t
_t: .quad l_a, l_b
.subsections_via_symbols
"""
FIRST = 'extern const char *t[]; int printf(const char *, ...); int main(void) { printf("%s", t[1]); return printf("ab", ""); }'


def merging(work):
    """Merged functions with exception tables, and strings that are aligned differently in each file."""
    for arch in "arm64", "x86_64":
        where = work / f"merge-{arch}"
        where.mkdir()
        for name, source in (("catches.cc", CATCHES), ("strings.s", STRINGS), ("first.c", FIRST)):
            (where / name).write_text(source)
            must("clang", f"--target={arch}-apple-macos13.0", "-O1", "-w", "-c", name, cwd=where)
        for objects in ["catches.o", "-lc++"], ["first.o", "strings.o"], ["strings.o", "first.o"]:
            args = ["-arch", arch, "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, *objects, "-lSystem", "-o", "out"]
            must(LINKERS["bald"], *args, "-O2", cwd=where)
            if (found := verdict("out", args, where)) != "right":
                ERRORS.append(f"{arch}, {objects}: {found}")


def tentative(work):
    """Of tentative definitions, the larger one says whether a name is hidden. Linkers differ on those of one size."""
    where = work / "tentative"
    where.mkdir()
    for size in 4, 8:
        for hidden in "", ".private_extern _v; ":
            (where / "unit.s").write_text(f".comm _v,{size},2; {hidden}")
            must("clang", "--target=x86_64-apple-macos13.0", "-c", "unit.s", "-o", f"{'hidden' if hidden else 'seen'}{size}.o", cwd=where)

    def command(a, b):
        return ["-arch", "x86_64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-dylib", a, b, "-lSystem", "-o", "out"]
    for made, args, why in [(("hidden4.o", "seen8.o"),) * 2 + ("right",), (("seen8.o", "hidden4.o"),) * 2 + ("right",),
                            (("hidden8.o", "seen4.o"),) * 2 + ("right",), (("seen4.o", "hidden8.o"),) * 2 + ("right",),
                            (("hidden4.o", "seen4.o"),) * 2 + ("right",), (("seen4.o", "hidden4.o"),) * 2 + ("right",),
                            (("seen8.o", "hidden4.o"), ("hidden8.o", "seen4.o"), "the export .*_v"),
                            (("hidden8.o", "seen4.o"), ("seen8.o", "hidden4.o"), "_v is not exported")]:
        for name, linker in LINKERS.items():
            must(linker, *command(*made), cwd=where)
            if not re.search(why, found := verdict("out", command(*args), where)):
                ERRORS.append(f"{name}, tentative {made} as {args}: {found}")


RENAMED = """__attribute__((weak)) int w(int x) { return x + 1; } int al(int); int (*p)(int) = al; int (*q)(int) = w;
int (*volatile r)(int); int f(int x) { r = al; r = w; return al(x) * w(x); }"""


def aliases(work):
    """Linkers ask dyld for an alias of a shared definition by its own name, or not at all if it is hidden."""
    for arch, minimum in (("arm64", "13.0"), ("x86_64", "13.0"), ("arm64", "11.0"), ("x86_64", "11.0")):
        where = work / f"alias-{arch}-{minimum}"
        where.mkdir()
        (where / "unit.c").write_text(RENAMED)
        must("clang", f"--target={arch}-apple-macos{minimum}", "-O1", "-c", "unit.c", cwd=where)
        base = ["-arch", arch, "-platform_version", "macos", minimum, minimum, "-syslibroot", SDK, "-dylib", "unit.o", "-alias", "_w", "_al",
                "-lSystem", "-o", "out"]
        kinds = {"shared": [], "hidden alias": ["-unexported_symbol", "_al"], "hidden target": ["-unexported_symbol", "_w"]}
        for name, linker in LINKERS.items():
            for made, more in kinds.items():
                must(linker, *base, *more, cwd=where)
                for asked, others in kinds.items():
                    found = verdict("out", [*base, *others], where)
                    # The Lean linker always asks for the target.
                    if (found == "right") != (made == asked):
                        ERRORS.append(f"{arch} {minimum}, {name}, {made} as {asked}: {found}")


def object_aliases(work):
    """An alias in an object that competes with another definition of its name. Apple's linkers (ld-1167.5 and its ld_classic) take it for a strong
    definition. To LLD (18 and 23.1.7) it is as weak as its target, and comes after all definitions. Bald goes by its name, and the Lean linker by LLD."""
    where = work / "object-aliases"
    where.mkdir()
    function = ".text\n.globl {0}\n{1}{0}:\n mov w0, #{2}\n ret\n.subsections_via_symbols\n"
    for name, source in (("user", ".text\n.globl _main\n_main: b _a\n.subsections_via_symbols\n"), ("target", function.format("_t", "", 1)),
                         ("weak_target", function.format("_t", ".weak_definition _t\n", 1)), ("other", function.format("_a", "", 2)),
                         ("weak_other", function.format("_a", ".weak_definition _a\n", 2)), ("common", ".comm _a,8,3\n"),
                         ("alias", ".globl _a\n_a = _t\n"), ("again", ".globl _a\n_a = _t\n.text\n nop\n")):
        (where / f"{name}.s").write_text(source)
        must("clang", "--target=arm64-apple-macos13.0", "-c", f"{name}.s", cwd=where)
    named = where / "ld64"
    named.symlink_to(BALD)
    linkers = {"Bald as ld64": (named, 0), "Bald as ld64.lld": (LINKERS["bald"], 1), "the Lean linker": (LINKERS["lean"], 1), "LLD": (LINKERS["lld"], 1)}
    # Whether the name means the target, for Apple's linkers and for LLD, or None if they refuse this.
    for target, other, expected in (("target", "other", (None, None)), ("weak_target", "other", (None, False)), ("target", "weak_other", (True, True)),
                                    ("weak_target", "weak_other", (True, False)), ("target", "common", (True, True)), ("weak_target", "common", (True, True)),
                                    ("target", "again", (None, None)), ("weak_target", "again", (None, True))):
        for order in ((target, "alias", other), (other, target, "alias"), ("alias", other, target), (other, "alias", target)):
            args = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-dylib", "user.o", *(f"{f}.o" for f in order), "-lSystem", "-o", "out"]
            for name, (linker, rule) in linkers.items():
                r = run(linker, *args, cwd=where)
                what = f"{name}, {' '.join(order)}"
                if expected[rule] is None or r.returncode:
                    if expected[rule] is not None or not r.returncode or "duplicate symbol" not in r.stdout:
                        ERRORS.append(f"{what}: {r.stdout or 'no error'}")
                    continue
                found = verdict("out", args, where, "bald" if name.startswith("Bald") else name)
                # With an alias that gives way, LLD 18 also leaves out the code of the weak target. LLD 23.1.5 keeps it.
                if name == "LLD" and not expected[rule] and found != "right":
                    if "(ltmp0, _a) overlap" not in found and "(ltmp0, _t) overlap" not in found:
                        ERRORS.append(f"{what}: {found}")
                    continue
                addresses = {symbol: address for address, symbol in re.findall(r"^([0-9a-f]+) \w (_[at])$", must("llvm-nm", "out", cwd=where), re.M)}
                if (addresses["_a"] == addresses["_t"]) != expected[rule] or found != "right":
                    ERRORS.append(f"{what}: {'the target' if addresses['_a'] == addresses['_t'] else 'not the target'}, {found}")


def numbers(work):
    """With -dead_strip a program need not export numbers that nothing uses. Weak ones can have names of Rust's, which it need not export either."""
    where = work / "numbers"
    where.mkdir()
    rust = "__RNvCs1234_7mycrate3foo"
    for name, source in (("number.s", ".globl _num\n_num = 5\n.globl _used\n_used = 6\n.globl _pin\n.no_dead_strip _pin\n_pin = 7\n"),
                         ("uses.c", "extern char used; char *p = &used; int main(void) { return p != 0; }"),
                         ("six.c", "char *p = (char *)6; int main(void) { return p != 0; }"),
                         ("rust.s", f".globl {rust}\n.weak_definition {rust}\n{rust} = 5\n"),
                         ("code.s", f".globl {rust}\n.weak_definition {rust}\n{rust}: .byte 0xc3\n.subsections_via_symbols\n")):
        (where / name).write_text(source)
        must("clang", "--target=x86_64-apple-macos13.0", "-O1", "-c", name, cwd=where)
    base = ["-arch", "x86_64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-lSystem", "-o", "out", "number.o"]
    strip = [*base, "uses.o", "-dead_strip"]
    hide = ["-unexported_symbol", rust]
    for made, args, why in ((strip, strip, "right"), (strip, [*strip, "-u", "_num"], "_num is not exported"),
                            (strip, [*strip, "-export_dynamic"], "_num is not exported"), (strip, strip[:-1], "_num is not exported"),
                            ([*base, "six.o", "-dead_strip"], strip, "_used is not exported"),
                            ([*strip, "-unexported_symbol", "_pin"], strip, "_pin is not exported"),
                            ([*strip, "rust.o", *hide], [*strip, "rust.o"], "right"),
                            ([*base, "uses.o", "rust.o", *hide], [*base, "uses.o", "rust.o"], "right"),
                            ([*base, "uses.o", "code.o", *hide], [*base, "uses.o", "code.o"], f"{rust} is not exported")):
        # LLD exports a number as if it were an address.
        for name, linker in (("bald", BALD), ("lean", LINKERS["lean"])):
            must(linker, *made, cwd=where)
            # The Lean linker keeps all numbers.
            wanted = "right" if name == "lean" and re.search("_num|_used", why) else why
            if wanted not in (found := verdict("out", args, where)) or wanted == "right" != found:
                ERRORS.append(f"{name}, {made[11:]} as {args[11:]}: {found}")


def uncut(work):
    """An object that doesn't promise that its sections may be cut stays whole, apart from what Apple's linkers cut into parts anyway."""
    where = work / "uncut"
    where.mkdir()
    text = ".text\n.globl _main\n_main: .byte 0xc3\n.section {}\n.p2align 3\n_part: .quad _held\n{}"
    promise, pin = ".subsections_via_symbols\n", ".desc _part, 16\n"
    lists = [f"__DATA,__objc_{name},regular" for name in ("classrefs", "catlist", "nlcatlist", "classlist", "nlclslist")]
    table, swap = "__DATA,__table,regular", "__DATA,__swap,interposing"
    for section, more, wanted in [(table, "", "is missing"), (swap, "", "is missing"), *((s, "", "^right") for s in lists), *((s, pin, "is missing") for s in (table, swap, lists[0]))]:
        # `cut` is `asks`, but for the promise or the mark.
        for name, source in (("asks", text.format(section, more) + (promise if more else "")), ("cut", text.format(section, "") + promise),
                             ("held", f".data\n.globl _held\n.private_extern _held\n_held: .quad 5\n{promise}")):
            (where / f"{name}.s").write_text(source)
            must("clang", "--target=x86_64-apple-macos13.0", "-c", f"{name}.s", cwd=where)
        base = ["-arch", "x86_64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-lSystem", "-dead_strip", "-o", "out"]
        for name, linker in (("bald", BALD), ("lean", LINKERS["lean"])):
            must(linker, *base, "held.o", "asks.o", cwd=where)
            if (found := verdict("out", [*base, "held.o", "asks.o"], where)) != "right":
                ERRORS.append(f"{name}, uncut {section} {more}: {found}")
            # A linker may keep what the claim doesn't ask for.
            if (found := verdict("out", [*base, "held.o", "cut.o"], where)) != "right":
                ERRORS.append(f"{name}, uncut {section} {more}, with more than needed: {found}")
            must(linker, *base, "held.o", "cut.o", cwd=where)
            if not re.search(wanted, found := verdict("out", [*base, "held.o", "asks.o"], where)):
                ERRORS.append(f"{name}, uncut {section} {more} without its part: expected {wanted}, got {found}")


def providers(work):
    """A library's strong definition comes before another library's weak one, whatever their order. Only a strong one hides an archive member."""
    where = work / "providers"
    where.mkdir()
    base = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK]
    for name, text in {"weak": ".globl _x\n.weak_definition _x\n_x: ret", "strong": ".globl _x\n_x: ret", "main": ".globl _main\n_main: bl _x\nret"}.items():
        (where / f"{name}.s").write_text(text + "\n.subsections_via_symbols\n")
        must("clang", "--target=arm64-apple-macos13.0", "-c", f"{name}.s", cwd=where)
    for name in "weak", "strong":
        must(LINKERS["bald"], *base, "-dylib", f"{name}.o", "-lSystem", "-install_name", f"@rpath/{name}", "-o", f"{name}.dylib", cwd=where)
    must("llvm-ar", "--format=darwin", "rcs", "libx.a", "strong.o", cwd=where)
    w, s, a = "weak.dylib", "strong.dylib", "libx.a"
    for order, provider in [([w, s], "@rpath/strong"), ([s, w], "@rpath/strong"), ([w], "@rpath/weak"), ([w, s, a], "@rpath/strong"),
                            ([s, w, a], "@rpath/strong"), ([w, a, s], None), ([a, s], None), ([w, a], None)]:
        args = [*base, "main.o", *order, "-lSystem", "-o", "out"]
        for name, linker in LINKERS.items():
            must(linker, *args, cwd=where)
            symbol = next(line for line in must("llvm-nm", "-m", "out", cwd=where).splitlines() if " _x" in line)
            found = verdict("out", args, where)
            if found != "right" or (f"(from {provider})" in symbol) != (provider is not None):
                ERRORS.append(f"{name}, {order}: {symbol}, {found}")
            # An image that takes the name from elsewhere is wrong.
            other = [*base, "main.o", *([w] if provider != "@rpath/weak" else [s]), "-lSystem", "-o", "out"]
            if verdict("out", other, where) == "right":
                ERRORS.append(f"{name}, {order}: also right for {other}")


def search(work):
    """Bald searches public libraries that others only pass on after the whole command line, as Apple's linkers do, and LLD does not."""
    where = work / "search"
    where.mkdir()
    base = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-L."]
    for name, text in {"own": ".globl _f\n_f: ret", "main": ".globl _main\n_main: bl _f\nret"}.items():
        (where / f"{name}.s").write_text(text + "\n.subsections_via_symbols\n")
        must("clang", "--target=arm64-apple-macos13.0", "-c", f"{name}.s", cwd=where)
    must("llvm-ar", "--format=darwin", "rcs", "libL.a", "own.o", cwd=where)
    # Which library passes on which, who has the name, the command, where Bald and LLD get it from, and what the object asks for. P is private, and
    # L an archive.
    for number, (passes, has, line, bald, lld, *asked) in enumerate((
        ({"A": "X"}, "X", "AL", None, "X"), ({"A": "X"}, "X", "LA", None, None), ({"A": "X"}, "X", "A", "X", "X"),
        ({"A": "P"}, "P", "AL", "A", "A"), ({"A": "X"}, "XB", "AB", "B", "X"), ({"A": "X"}, "XY", "AYX", "Y", "X"),
        ({"A": "X"}, "X", "ALX", None, "X"), ({"A": "X"}, "X", "AXL", "X", "X"),
        ({"A": "Y", "B": "X"}, "XY", "BA", "Y", "X"), ({"A": "WY", "W": "X"}, "XY", "A", "Y", "X"),
        ({"A": "YX"}, "XY", "A", "X", "X"), ({"A": "P", "P": "X"}, "X", "AL", None, "X"),
        ({"A": "X"}, "XB", "A", "X", "X", "B"), ({"A": "X"}, "XB", "A", "B", "X", "XB"), ({"A": "X"}, "XY", "", "Y", "X", "AY"), ({}, "AB", "", "A", "A", "BA"),
        ({"A": "X"}, "X", "A", "X", "X", "L"), ({"A": "X"}, "X", "", None, "X", "AL"), ({}, "Z", "", None, None, "ZL"), ({}, "A", "", "A", "A", "LA"))):
        case = where / str(number)
        case.mkdir()
        targets = "[ arm64-macos, x86_64-macos ]"
        path = lambda n: f"/usr/lib/system/lib{n}.dylib" if n == "P" else f"/usr/lib/lib{n}.dylib"
        for n in "ABPWXYZ":
            listed = ", ".join(f"'{path(o)}'" for o in passes.get(n, ""))
            (case / f"lib{n}.tbd").write_text(stub(path(n), [f"_{n}"] + ["_f"] * (n in has),
                                                   f"reexported-libraries:\n  - targets: {targets}\n    libraries: [ {listed} ]\n" * (n in passes)))
        (case / "main.s").write_text((where / "main.s").read_text() + "".join(f'.linker_option "-l{n}"\n' for n in "".join(asked)))
        must("clang", "--target=arm64-apple-macos13.0", "-c", "main.s", cwd=case)
        args = [*base, f"-L{case}", case / "main.o", *(f"-l{n}" for n in line), "-lSystem", "-o", "out"]
        for name, linker in LINKERS.items():
            must(linker, *args, cwd=where)
            symbol = next(line for line in must("llvm-nm", "-m", "out", cwd=where).splitlines() if " _f" in line)
            right = bald if name == "bald" else lld
            if (found := verdict("out", args, where, name)) != "right" or ("(from " in symbol) != (right is not None) or f"(from lib{right})" not in symbol and right:
                ERRORS.append(f"{name}, {passes} {line} {asked}: {symbol}, {found}")
            if ((found := verdict("out", args, where, "lld" if name == "bald" else "bald")) == "right") != (bald == lld):
                ERRORS.append(f"{name}, {passes} {line} {asked} in the other order: {found}")


def simulator(work):
    """Images for old simulators name the device's platform, since only their processor tells them apart. Newer ones name the simulator."""
    libraries = work / "simulator" / "sdk/usr/lib"
    libraries.mkdir(parents=True)
    stub = (SDK / "usr/lib/libSystem.tbd").read_text()
    (libraries / "libSystem.tbd").write_text(re.sub(r"targets: \[[^]]*\]", "targets: [ x86_64-ios-simulator, x86_64-ios ]", stub))
    where = work / "simulator"
    (where / "main.c").write_text("int main(void) { return 0; }")

    def args(platform, minimum, name):
        return ["-arch", "x86_64", "-platform_version", platform, minimum, minimum, "-syslibroot", "sdk", "main.o", "-lSystem", "-o", name]

    for minimum, device in ("12.0", True), ("14.0", False):
        must("clang", f"--target=x86_64-apple-ios{minimum}-simulator", "-c", "main.c", cwd=where)
        for name, linker in LINKERS.items():
            must(linker, *args("ios-simulator", minimum, name), cwd=where)
            old = "LC_VERSION_MIN_IPHONEOS" in must("llvm-objdump", "--macho", "--private-headers", name, cwd=where)
            if (found := verdict(name, args("ios-simulator", minimum, name), where)) != "right" or old != (device and name != "lean"):
                ERRORS.append(f"iOS simulator {minimum}, {name}: {found}")
    must("clang", "--target=x86_64-apple-ios14.0", "-c", "main.c", cwd=where)
    must(LINKERS["lean"], *args("ios", "14.0", "device"), cwd=where)
    if "wrong platforms" not in (found := verdict("device", args("ios-simulator", "14.0", "device"), where)):
        ERRORS.append(f"a device's image for a new simulator: {found}")


def stub(name, exports, more=""):
    symbols = ", ".join(f"'{e}'" for e in exports)
    return (f"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64-macos, x86_64-macos ]\ninstall-name: '{name}'\n{more}"
            f"exports:\n  - targets: [ arm64-macos, x86_64-macos ]\n    symbols: [ {symbols} ]\n...\n")


def libraries(work):
    """How an image loads a library that it can do without, that is passed on, or that a name has moved to."""
    for arch in "arm64", "x86_64":
        where = work / f"libraries-{arch}"
        where.mkdir()
        targets = "[ arm64-macos, x86_64-macos ]"
        passes = f"reexported-libraries:\n  - targets: {targets}\n    libraries: [ '/usr/lib/libinner.dylib' ]\n"
        (where / "libinner.tbd").write_text(stub("/usr/lib/libinner.dylib", ["_inner", "_inner2"]))
        (where / "libouter.tbd").write_text(stub("/usr/lib/libouter.dylib", ["_outer"], passes))
        (where / "libthird.tbd").write_text(stub("/usr/lib/libthird.dylib", ["_third"], passes))
        (where / "libnew.tbd").write_text(stub("/usr/lib/libnew.dylib", ["_moved", "_stays", "$ld$previous$/usr/lib/libold.dylib$1.0$1$10.0$14.0$_moved$"]))
        for name, source in {
            "main": "extern int inner(void) __attribute__((weak_import)); int main(void) { return inner ? inner() : 0; }",
            "unused": "int inner2(void); int unused(void) { return inner2(); }",
            "both": "int inner(void); int outer(void); int main(void) { return inner() + outer(); }",
            "asks": '__asm__(".linker_option \\"-linner\\""); int inner(void); int outer(void); int main(void) { return inner() + outer(); }',
            "three": "int inner(void); int outer(void); int third(void); int main(void) { return inner() + outer() + third(); }",
            "moved": "int moved(void); int main(void) { return moved(); }",
            "none": "int main(void) { return 0; }",
            "own": "int own(void) { return 1; }",
        }.items():
            (where / f"{name}.c").write_text(source)
            must("clang", f"--target={arch}-apple-macos13.0", "-O1", "-c", f"{name}.c", cwd=where)
        base = ["-arch", arch, "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "-L.", "-lSystem"]
        dylib = ["-dylib", "own.o"]
        # What to link, another command that the image is wrong for, and why.
        for args, other, why, *loads in (
            # Only code that nothing uses can't do without the library.
            (["main.o", "unused.o", "-linner", "-dead_strip"], ["main.o", "-linner", "-dead_strip"], "may be missing", "libinner"),
            (["moved.o", "-lnew"], ["none.o", "-lnew"], None, "libold"),
            (["none.o"], ["none.o", "-lnew"], "libnew.dylib is not loaded"),
            (["both.o", "-weak-louter"], ["both.o", "-louter"], "wrong library|does not lead to", "WEAK.*libouter", "libinner"),
            (["asks.o", "-weak-louter"], ["asks.o", "-louter"], "wrong library|does not lead to", "libinner"),
            (["three.o", "-lthird", "-weak-louter"], ["three.o", "-lthird", "-louter"], "wrong library|does not lead to", "LOAD_DYLIB.*libthird"),
            # The command itself asks for that library.
            (["both.o", "-weak-louter", "-linner"], ["both.o", "-weak-louter"], "wrong library|does not lead to", "WEAK.*libouter", "LOAD_DYLIB.*libinner"),
            ([*dylib, "-weak-linner", "-reexport-linner"], [*dylib, "-weak-linner"], "wrong library", "REEXPORT.*libinner"),
            ([*dylib, "-reexport-linner", "-weak-linner"], [*dylib, "-weak-linner"], "wrong library", "REEXPORT.*libinner"),
        ):
            for name, linker in LINKERS.items():
                must(linker, *base, *args, "-o", name, cwd=where)
                commands = re.sub(r"\s+", " ", must("llvm-objdump", "--macho", "--private-headers", name, cwd=where))
                shown = re.findall(r"cmd LC_\w*DYLIB cmdsize \d+ name \S+", commands)
                if missing := [x for x in loads if not any(re.search(x, line) for line in shown)]:
                    ERRORS.append(f"{arch}, {name} {args}: no {missing} in {shown}")
                found = verdict(name, [*base, *args, "-o", name], where)
                expected = "wrong library|against its uses|does not lead to" if name == "lld" and "-weak-louter" in args else "^right"
                if not re.search(expected, found):
                    ERRORS.append(f"{arch}, {name} {args}: {found}")
                if why and name != "lean" and not re.search(why, found := verdict(name, [*base, *other, "-o", name], where)):
                    ERRORS.append(f"{arch}, {name} {args} as {other}: expected {why}, got {found}")


def zeros(work):
    """An assembler file can have a length of zero before or between the records of its __eh_frame. What follows must still unwind."""
    where = work / "zeros"
    where.mkdir()
    cie = "Lc{0}: .long 20\n.long 0\n.byte 1\n.asciz \"zR\"\n.byte 1, 0x78, 30, 1, 0x10, 0xc, 31, 0\n.p2align 3\n"
    fde = ".long 28\nLp{0}: .long Lp{0}-Lc{0}\n.quad {1}-.\n.quad 8\n.byte 0, 0x44, 0xe, 16\n.p2align 3\n"
    for file, names, before, between in ("late.s", "ab", ".quad 0\n", ""), ("split.s", "cd", "", ".quad 0\n"), ("plain.s", "ef", "", ""):
        code = "".join(f".globl _{name}\n.p2align 2\n_{name}: nop\nret\n" for name in names)
        frames = between.join(cie.format(i) + fde.format(i, f"_{name}") for i, name in enumerate(names))
        (where / file).write_text(f"{code}.section __TEXT,__eh_frame,coalesced,no_toc+strip_static_syms+live_support\n.p2align 3\n"
                                  f"{before}{frames}.subsections_via_symbols\n")
    (where / "main.c").write_text("void a(void), b(void), c(void), d(void), e(void), f(void); int main(void) { a(); b(); c(); d(); e(); f(); return 0; }")
    for name in "late.s", "split.s", "plain.s", "main.c":
        must("clang", "--target=arm64-apple-macos13.0", "-O1", "-c", name, cwd=where)
    args = ["-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-syslibroot", SDK, "main.o", "late.o", "split.o", "plain.o", "-lSystem", "-o", "out"]
    # LLD leaves out the records after the zeros.
    for name, wanted in ("bald", "right"), ("lean", "right"), ("lld", "unwind"):
        must(LINKERS[name], *args, cwd=where)
        if wanted not in (found := verdict("out", args, where)):
            ERRORS.append(f"{name}, zeros among unwind records: {found}")


def main():
    count, first = [*map(int, sys.argv[1:]), *(150, 0)[len(sys.argv) - 1:]][:2]
    with tempfile.TemporaryDirectory() as directory:
        root = Path(os.environ.get("KEEP", directory))
        (Path(directory) / "damage").mkdir()
        damage(Path(directory) / "damage")
        folding(Path(directory))
        merging(Path(directory))
        tentative(Path(directory))
        aliases(Path(directory))
        object_aliases(Path(directory))
        numbers(Path(directory))
        uncut(Path(directory))
        providers(Path(directory))
        search(Path(directory))
        simulator(Path(directory))
        libraries(Path(directory))
        zeros(Path(directory))
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            # In 21096, Bald once ran the initializers of a member that it loads for a tentative name too early.
            found = list(pool.map(one, ((root, seed) for seed in sorted({21096, *range(first, first + count)}))))
    print(f"random links: {dict(Counter(r for r, _ in found))}")
    for what, n in Counter(known for _, known in found if known).items():
        print(f"{n} times LLD {what}")
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
