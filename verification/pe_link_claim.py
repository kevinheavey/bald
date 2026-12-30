#!/usr/bin/env python3
"""Check the claim about whole PE links on random programs.

Files define, use and override a few names, partly weak or in COMDAT groups, loose
and in libraries that need each other. Bald, LLD, GNU ld and the Lean linker must
agree on whether a link succeeds, and every file must be right for the command
(`PeLinkMeaningReplay`). pe_link_programs.py checks the same of real programs, and
pe_link_meaning.py that changed files are refused. The arguments say how many
random links there are, and the seed of the first.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

LEAN = Path(os.environ["LEAN_PATH"])
LLD, BALD = Path(os.environ["LLD_DIR"]), Path(os.environ["BALD_DIR"])
CLANG, LIB = "clang", "llvm-lib"
AR = shutil.which("llvm-ar") or shutil.which("llvm-ar-18")
DLLTOOL = shutil.which("llvm-dlltool") or shutil.which("llvm-dlltool-18")
NAMES = ("f", "g", "h", "k")
# What Clang, LLD's two drivers and GNU ld call the machines.
MACHINES = {"x64": ("x86_64", "i386pep", "x86_64-w64-mingw32-ld"), "x86": ("i686", "i386pe", "i686-w64-mingw32-ld"),
            "arm64": ("aarch64", "arm64pe", None)}
ERRORS = []


def unit(rnd, i, gnu, own, orphans, weakly):
    """A file in C++ or C that defines the names in `own`. Nothing defines those in `orphans`.
    `weakly` is the share of weak definitions."""
    cxx = rnd.random() < 0.3
    out = ["__declspec(dllimport) int away(int); int near(int);"]
    weak = [n for n in NAMES if n not in own and (n in orphans or gnu and rnd.random() < 0.2)]
    out += [f"{'__attribute__((weak)) ' if n in weak else ''}int {n}(int);" for n in NAMES]
    for n in own:
        marks = "weak" if rnd.random() < weakly else "noinline"
        other = rnd.choice([x for x in NAMES if x != n and x not in weak])if rnd.random() < 0.6 and len(weak) < 3 else None
        body = f"{other}(x) + " if other else ""
        out.append(f"__attribute__(({marks})) int {n}(int x) {{ return {body}{i * 10 + 1}; }}")
    body = []
    for n in NAMES:
        if n in weak:
            body.append(f"if ({n}) t += {n}(t);")
        elif rnd.random() < 0.5:
            body.append(rnd.choice((f"t += {n}(3);", f"{{ int (*volatile p)(int) = {n}; t += p(1); }}")))
    if rnd.random() < 0.4:
        out.append("extern int tentative[];" if cxx or rnd.random() < 0.5 else f"int tentative[{rnd.randint(1, 9)}];")
        body.append("t += tentative[0];")
    if rnd.random() < 0.4:
        out.append(f"__declspec(selectany) extern const int chosen = {7 if rnd.random() < .8 else i};" if cxx or not gnu else
                   f"__attribute__((weak)) int chosen = {i};")
        body.append("t += chosen;")
    if rnd.random() < 0.2:
        body.append(rnd.choice(("t += away(t);", "t += near(t);")))
    if rnd.random() < 0.4:
        out.append(f"static int state_{i} = 5; static void begin_{i}(void) {{ state_{i}++; }}")
        section = ".ctors" if gnu else ".CRT$XCU"
        out.append(f'__attribute__((section("{section}"), used)) static void (*const at_{i})(void) = begin_{i};')
    out.append(f"int use_{i}(void) {{ volatile int t = {i}; {' '.join(body)} return t; }}")
    if cxx:
        out = ['extern "C" {', *out, "}", "template <int N> __attribute__((noinline)) int same(int x) { return x + N; }",
               f'extern "C" int use_same_{i}(void) {{ return same<{rnd.randint(1, 3)}>(1); }}']
    return "cc" if cxx else "c", out


def run(*args, where):
    subprocess.run([str(a) for a in args], cwd=where, check=True, stdout=subprocess.DEVNULL)


def command(work, rnd, machine, gnu, bfd):
    """Write files, and return the arguments that link them, without the output."""
    arch, emulation, _ = MACHINES[machine]
    compiler = [CLANG, f"--target={arch}-{'w64-mingw32' if gnu else 'pc-windows-msvc'}", "-ffreestanding", "-fno-exceptions",
                "-fno-asynchronous-unwind-tables" if rnd.random() < 0.3 else "-fasynchronous-unwind-tables", "-c"]
    count = rnd.randint(2, 6)
    objects, uses = [], []
    # Two weak definitions of one name are an error for `lld-link`, and GNU ld seldom takes one.
    owners = {n: rnd.sample(range(count), rnd.randint(1, count) if gnu and not bfd else 1 if rnd.random() < 0.97 else 2) for n in NAMES}
    # An optional name that nothing defines. For LLD's own driver only one file can have it.
    orphans = [n for n in NAMES if gnu and rnd.random() < 0.15]
    owners.update((n, []) for n in orphans)
    for i in range(count):
        suffix, source = unit(rnd, i, gnu, [n for n in NAMES if i in owners[n]], orphans,
                              0.05 if bfd else 0.97 if gnu else 0.5)
        path = work / f"u{i}.{suffix}"
        path.write_text("\n".join(source) + "\n")
        sections = ["-ffunction-sections", "-fdata-sections"] if rnd.random() < 0.5 else []
        common = ["-fcommon"] if suffix == "c" else ["-std=c++17"]
        run(*compiler, *sections, *common, rnd.choice(("-O0", "-O1")), path.name, "-o", f"u{i}.o", where=work)
        objects.append(f"u{i}.o")
        uses += [f"use_{i}"] + ([f"use_same_{i}"] if suffix == "cc" else [])
    called = [u for u in uses if rnd.random() < 0.7] or uses[:1]
    lists = "" if gnu else ('__attribute__((section(".CRT$XCA"))) void (*const first[1])(void) = {0};'
                            '__attribute__((section(".CRT$XCZ"))) void (*const last[1])(void) = {0};')
    walk = ("extern void (*__CTOR_LIST__[])(void);" if gnu else "")
    begin = "for (int i = 1; __CTOR_LIST__[i]; i++) __CTOR_LIST__[i]();" if gnu else \
        "for (void (*const *volatile p)(void) = first; p < last; p++) if (*p) (*p)();"
    main = [lists, walk, "int tentative[2];", *(f"int {u}(void);" for u in called), "int start(void) {", begin if rnd.random() < 0.7 else "",
            "return " + " + ".join(f"{u}()" for u in called) + "; }"]
    (work / "main.c").write_text("\n".join(main) + "\n")
    run(*compiler, "-O1", "main.c", "-o", "main.o", where=work)
    (work / "far.def").write_text("LIBRARY far.dll\nEXPORTS\n away\n near\n")
    if gnu:
        run(DLLTOOL, "-m", {"x64": "i386:x86-64", "x86": "i386", "arm64": "arm64"}[machine], "-d", "far.def", "-l", "libfar.a", where=work)
    else:
        run(LLD / "lld-link", "/lib", "/def:far.def", f"/machine:{machine}", "/out:far.lib", where=work)
    rnd.shuffle(objects)
    items = ["main.o"]
    while objects:
        n = rnd.choice((1, 1, 2, 3))
        some, objects = objects[:n], objects[n:]
        if rnd.random() < 0.5:
            items += some
        else:
            library = f"lib{len(items)}.a" if gnu else f"l{len(items)}.lib"
            run(AR, "rcs", library, *some, where=work)
            whole = rnd.random() < 0.2
            items += (["--whole-archive", library, "--no-whole-archive"] if gnu else [f"/wholearchive:{library}"]) if whole else [library]
    if gnu and rnd.random() < 0.5:
        items = [items[0], "--start-group", *items[1:], "--end-group"]
    items.append("libfar.a" if gnu else "far.lib")
    dll = rnd.random() < 0.3
    mark = "_" if machine == "x86" else ""
    asked = rnd.sample(uses, rnd.randint(0, 2))

    def maybe(chance, *choices):
        return [rnd.choice(choices)] if rnd.random() < chance else []

    if gnu:
        return ["-m", emulation, "-e", f"{mark}start", *items, *(["--shared"] if dll else []),
                *(a for u in asked for a in ("-u", mark + u)),
                *maybe(.4, "--gc-sections"), *maybe(.3, "-s", "-S"), *maybe(.2, "--image-base=0x10000000"), *maybe(.2, "--subsystem=windows"),
                *maybe(.1, "--stack=0x200000,0x2000"), *maybe(.1, "--major-subsystem-version=5"), *maybe(.1, "--section-alignment=8192")]
    fixed = machine != "arm64" and not dll and rnd.random() < 0.2
    return ["/entry:start", "/nodefaultlib", f"/subsystem:{rnd.choice(('console', 'windows', 'console,6.02'))}", *items,
            *(["/dll"] if dll else []), *(f"/export:{u}" for u in asked if dll or rnd.random() < .3), *(f"/include:{mark}{u}" for u in asked),
            *(["/fixed"] if fixed else []), *maybe(.3, "/opt:ref", "/opt:noref", "/opt:noref,icf", "/opt:ref,noicf"),
            *maybe(.1, f"/alternatename:{mark}f={mark}g"), *maybe(.2, "/base:0x20000000"), *maybe(.1, "/merge:.rdata=.data"),
            *maybe(.1, "/largeaddressaware", "/largeaddressaware:no"), *maybe(.2, "/safeseh:no"), *maybe(.2, "/debug:dwarf"),
            *maybe(.1, "/heap:0x200000,0x2000"), *maybe(.1, "/align:8192"),
            *maybe(.2, "/incremental:no")]


def verdict(work, output, name, args, left=0):
    r = subprocess.run([LEAN / "PeLinkMeaningReplay", output, name, *args], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode == 0 and not r.stdout.startswith("outside") and f", {left} left out of the template" not in r.stdout:
        return f"wrong count: {r.stdout.strip()}"
    return ("outside" if r.stdout.startswith("outside") else "right") if r.returncode == 0 else f"wrong: {r.stdout.strip()}"


def one(item):
    root, seed = item
    rnd = random.Random(seed)
    work = root / str(seed)
    work.mkdir()
    machine = rnd.choice(("x64", "x64", "x86", "arm64"))
    called = rnd.choice(("lld-link", "lld-link", "link", "ld.lld", "ld"))
    gnu = called.startswith("ld")
    if called == "ld" and machine == "arm64":
        called = "ld.lld"  # Nobody has a GNU ld for it.
    args = command(work, rnd, machine, gnu, called == "ld")
    if machine == "x86" and not gnu and "/safeseh:no" not in args:
        args.append("/safeseh:no")
    # Nobody has Microsoft's linker here.
    other = {"lld-link": LLD / "lld-link", "ld.lld": LLD / "ld.lld", "ld": MACHINES[machine][2], "link": None}[called]
    linkers = {"bald": BALD / "ld.lld", "incremental": BALD / "ld.lld", "lean": LEAN / "PeLinkMain", **({"other": other} if other else {})}
    results, reasons = {}, {}
    for name, linker in linkers.items():
        (work / name).mkdir()
        program = linker
        if name != "other":
            program = work / name / called
            program.symlink_to(Path(linker).resolve())
        output = f"{name}/out.{'dll' if '/dll' in args or '--shared' in args else 'exe'}"
        full = [*args, *(["-o", output] if gnu else [f"/out:{output}"])]
        env = {**os.environ, "BALD_CACHE": "0", "BALD_INCREMENTAL": str(int(name == "incremental"))}
        made = subprocess.run([program, *full], cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        results[name] = verdict(work, output, called, full) if made.returncode == 0 else "refused"
        reasons[name] = made.stdout[-300:]
    # GNU ld does not take a weak definition for what another file needs. Bald and the Lean linker do. Its own files can be wrong: it
    # exports the import descriptors of libraries, keeps exception rows of functions that it drops, and gives a field any value if a
    # null address is out of its reach. Bald and the Lean linker do the last only for a direct call or jump to a weak name that nothing
    # defines, and refuse it elsewhere even in code that nothing calls.
    if called == "ld" and ("undefined reference" in reasons["other"] or results["other"].startswith("wrong") or
                           "relocation truncated to fit" in reasons["bald"]):
        results.pop("other")
    # LLD reports a duplicate if a library member is loaded for a name that a later object defines. Bald and the Lean linker leave the
    # member out, as Microsoft's linker does.
    if other and called != "ld" and "duplicate symbol" in reasons["other"] and results["bald"] == results["lean"] == "right":
        results.pop("other")
    if "outside" in results.values():
        results = {"bald": "outside"}
    if len(set(results.values())) != 1 or any(r.startswith("wrong") for r in results.values()):
        ERRORS.append(f"seed {seed}, {called} {machine}: {results}\n  {' '.join(args)}\n  " +
                      "\n  ".join(f"{k}: {v.strip()}" for k, v in reasons.items() if v.strip()))
    else:
        shutil.rmtree(work)
    if os.environ.get("PE_LINK_CLAIM_WHY") and results["bald"] == "refused":
        print(seed, called, machine, reasons["bald"][:160].replace("\n", " "), "| other:", reasons.get("other", "")[:150].replace("\n", " "))
    return called, machine, results["bald"].split(":")[0]


def damage(work):
    """A program that imports more than its inputs ask for. Nothing else is wrong with it."""
    sources = {"main.c": "__declspec(dllimport) int near(int); int start(void) { return near(1); }",
               "more.c": "__declspec(dllimport) int away(int); int more(void) { return away(1); }"}
    for name, source in sources.items():
        (work / name).write_text(source)
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", name, "-o", name.replace(".c", ".o"), where=work)
    (work / "far.def").write_text("LIBRARY far.dll\nEXPORTS\n away\n near\n")
    run(LLD / "lld-link", "/lib", "/def:far.def", "/machine:x64", "/out:far.lib", where=work)
    args = ["/entry:start", "/subsystem:console", "/nodefaultlib", "/opt:noref", "/out:out.exe", "main.o"]
    for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link")):
        subprocess.run([linker, *args, "more.o", "far.lib"], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
        good, bad = (verdict(work, "out.exe", "lld-link", [*args, *more, "far.lib"]) for more in (["more.o"], []))
        if good != "right" or "imports something" not in bad:
            ERRORS.append(f"{name}, another import: {good}, {bad}")


def hinted(work, machine):
    """An import whose library has a hint, as Microsoft's do. A DLL that is loaded late is asked by name alone, so linkers leave the hint out."""
    (work / "main.c").write_text("__declspec(dllimport) int nearby(int);\nint start(void) { return nearby(1); }\n"
                                 "void *__stdcall __delayLoadHelper2(const void *row, void **slot) { return 0; }\n")
    run(CLANG, f"--target={MACHINES[machine][0]}-pc-windows-msvc", "-O1", "-c", "main.c", "-o", "main.o", where=work)
    (work / "far.def").write_text("LIBRARY far.dll\nEXPORTS\n nearby\n")
    run(LLD / "lld-link", "/lib", "/def:far.def", f"/machine:{machine}", "/out:far.lib", where=work)
    # An import record starts with 0, 0xffff and version 0, and has the hint at 16.
    library = bytearray((work / "far.lib").read_bytes())
    record = library.index(b"\0\0\xff\xff\0\0")
    library[record + 16:record + 18] = (7).to_bytes(2, "little")
    (work / "far.lib").write_bytes(library)
    for delayed in (False, True):
        args = ["/entry:start", "/subsystem:console", "/safeseh:no", *(["/delayload:far.dll"] if delayed else []), "/out:out.exe", "main.o", "far.lib"]
        for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link"), ("lean", LEAN / "PeLinkMain")):
            program = work / name / "lld-link"
            program.parent.mkdir(exist_ok=True)
            program.unlink(missing_ok=True)
            program.symlink_to(linker.resolve())
            subprocess.run([program, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
            made = (work / "out.exe").read_bytes()
            place = made.index(b"nearby\0") - 2
            for hint in (0, 7, 9):
                (work / "out.exe").write_bytes(made[:place] + hint.to_bytes(2, "little") + made[place + 2:])
                found = verdict(work, "out.exe", "lld-link", args)
                if hint == 7 or delayed and hint == 0:
                    good = found == "right"
                else:
                    good = found.startswith("wrong") and "the slot at" in found
                if not good:
                    ERRORS.append(f"{name} {machine}, hint {hint} for a DLL that is loaded {'late' if delayed else 'at once'}: {found}")


def unnamed(work, machine):
    """A DLL that names no exports has those that its linker chooses. LLD leaves out more libraries than GNU ld, so each file is wrong for the other name."""
    decorated = "_" if machine == "x86" else ""
    target = f"--target={MACHINES[machine][0]}-w64-mingw32"
    libraries = {"libgcc.a": "in_gcc", "libgcc_eh.a": "in_unwinder", "libwinpthread.a": "in_threads", "libuser.dll.a": "in_import", "libuser.a": "in_library"}
    head = f'int head(void) __asm__("{decorated}_head_user"); int head(void) {{ return 1; }}\n'
    sources = {"api": "int tentative; int data = 1; int in_start(void);\n" + "".join(f"int {name}(void);\n" for name in libraries.values()) +
               f"int api(void) {{ return tentative + in_start() + {' + '.join(f'{name}()' for name in libraries.values())}; }}\n",
               "crt2": "int in_start(void) { return 2; }\nint __stdcall DllMain(void *a, unsigned b, void *c) { return 1; }\n",
               **{name: f"int {name}(void) {{ return 3; }}\n" + (head if name == "in_library" else "") for name in libraries.values()}}
    for name, source in sources.items():
        (work / f"{name}.c").write_text(source)
        run(CLANG, target, "-O1", "-fcommon", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
    for library, member in libraries.items():
        run(AR, "rcs", library, f"{member}.o", where=work)
    entry = "_DllMain@12" if machine == "x86" else "DllMain"
    args = ["-m", MACHINES[machine][1], "--shared", "-e", entry, "crt2.o", "api.o", *libraries, "-o", "out.dll"]
    makers = {("lld", "ld.lld"): LLD / "ld.lld", ("bald", "ld.lld"): BALD / "ld.lld", ("lean", "ld.lld"): LEAN / "PeLinkMain"}
    if gnu := MACHINES[machine][2]:
        makers |= {("GNU", "ld"): shutil.which(gnu), ("bald", "ld"): BALD / "ld", ("lean", "ld"): LEAN / "PeLinkMain"}
    for (name, called), linker in makers.items():
        program = work / name / called
        program.parent.mkdir(exist_ok=True)
        program.symlink_to(Path(linker).resolve())
        subprocess.run([program, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
        found = verdict(work, "out.dll", called, args)
        other = verdict(work, "out.dll", {"ld": "ld.lld", "ld.lld": "ld"}[called], args)
        expected = "in_threads is not exported" if called == "ld.lld" else "export [in_threads] was not asked for"
        if found != "right" or expected not in other:
            ERRORS.append(f"{name} as {called} {machine}, exports that nobody named: {found}, and by the other rule: {other}")
        # The file for the other rule lacks an export or has one too many. This one lacks a function that every linker exports.
        made = bytearray((work / "out.dll").read_bytes().replace(b"\0in_library\0", b"\0in_librarz\0"))
        # GNU ld writes a checksum. Zero stands for none.
        checksum = int.from_bytes(made[0x3C:0x40], "little") + 88
        made[checksum:checksum + 4] = bytes(4)
        (work / "out.dll").write_bytes(made)
        lost = verdict(work, "out.dll", called, args)
        if "in_library is not exported" not in lost and "export [in_librarz] was not asked for" not in lost:
            ERRORS.append(f"{name} as {called} {machine}, without the export in_library: {lost}")


def shared(work, machine):
    """Which definitions a DLL exports if it names none, for every name that a linker knows and some like them. The names are of symbols, files and libraries."""
    decorated = "_" if machine == "x86" else ""
    text = (Path(__file__).parent / "PeLinkReserved.lean").read_text().split("def lldReserved")[1].split("def Reserved.has")[0]
    words = {word for quoted in re.findall(r'"((?:[^"\\]|\\\s)*)"', text) for word in quoted.replace("\\", " ").split()}
    startup = sorted(word for word in words if word.endswith(".o"))
    libraries = sorted(word for word in words if word.startswith("lib") and "{" not in word) + ["libclang_rt.builtins-x86_64"]
    names = {name for word in words - {*startup, *libraries} if re.fullmatch(r"\.?[A-Za-z_][\w@]*", word)
             for name in (word, f"{word}x", f"x{word}", f"_{word}", f"__{word}", word.removeprefix("_"), f"{word}@4", word.split("@")[0], f"@{word}@4")}
    # Bald leaves out the names that linkers define for ARM64EC, and LLD doesn't. Linkers define or read the others themselves.
    own = "load_config_used|chpe_metadata|os_arm64x|ImageBase|image_base|^__imp_|^_?begin$"
    names = sorted(name for name in names if name and not re.search(own, name) and (machine != "x86" or name[0] in "_@"))
    files, wanted = {}, []

    def unit(path, symbols):
        (work / path).parent.mkdir(exist_ok=True)
        (work / "unit.s").write_text(".text\n" + "".join(f'.globl "{s}"\n"{s}": ret\n' for s in symbols))
        run(CLANG, f"--target={MACHINES[machine][0]}-w64-mingw32", "-c", "unit.s", "-o", path, where=work)

    def define(member, library=None):
        """A function in a file of its own, perhaps in a library."""
        wanted.append(f"{decorated}u{len(wanted)}")
        unit(f"in/{member}" if library else member, wanted[-1:])
        if library:
            run(AR, "rcs", library, f"in/{member}", where=work)
        files[library or member] = None

    unit("names.o", [f"{decorated}begin", *names])
    for file in startup:
        define(file)
        define(f"x{file}")
        define(file, f"startup{len(wanted)}.a")
    for library in libraries:
        for ending in (".a", ".dll.a", ".x.a", ".lib", "x.a", "-x.a", "") if library in ("libgcc", "libc++") else (".a",):
            define("member.o", library + ending)
    few = ["names.o", *list(files)[:6], "libgccx.a"]
    chosen = lambda count: [option for name in wanted[:count] for option in ("-u", name)]
    every = ["names.o", *files]
    ways = {"by name": [*chosen(None), *every], "whole": ["--whole-archive", *every], "without names": [*chosen(6), "--exclude-symbols", "u1,u2:u3,u4", *few]}
    gnu = shutil.which(MACHINES[machine][2])
    for given in ("libgccx.a", "startup2.a:libgccx.a", "startup2.a,libgccx.a", "all", "./startup2.a", "startup2") if gnu else ():
        ways[f"without {given}"] = ["--exclude-libs", given, "--whole-archive", *few]

    def link(item):
        (what, inputs), called = item
        if called == "ld.lld" and "--exclude-libs" in inputs:
            return
        found = {}
        for name, linker in (("theirs", gnu if called == "ld" else LLD / called), ("bald", BALD / called), ("lean", LEAN / "PeLinkMain")):
            if not linker:
                continue
            home = work / f"{list(ways).index(what)}-{name}"
            home.mkdir(exist_ok=True)
            (home / called).symlink_to(Path(linker).resolve())
            out = f"{home.name}/{called}.dll"
            args = ["-m", MACHINES[machine][1], "--shared", "-e", f"{decorated}begin", "-o", out, *inputs]
            subprocess.run([home / called, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL)
            found[name] = set(exported((work / out).read_bytes()))
            if (result := verdict(work, out, called, args)) != "right":
                ERRORS.append(f"{name} as {called} {machine}, exports of every definition, {what}: {result}")
        for name, exports in found.items():
            if other := exports ^ found.get("theirs", exports):
                ERRORS.append(f"{name} as {called} {machine}, exports of every definition, {what}: differs in {sorted(other)[:9]}")
        if len(found["bald"]) < 50:
            ERRORS.append(f"{called} {machine}, {what}: only {len(found['bald'])} exports")

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(link, ((way, called) for way in ways.items() for called in ("ld", "ld.lld"))))


# Functions for `--kill-at` in the order of the file, the names that a definition file lists, and the exports of LLD and of GNU ld with their functions.
# LLD goes by the order of the list, and GNU ld by that of the whole names. For definitions that nobody listed LLD has the order of a hash table, so
# the claim is not about LLD's rules if there are two with one name.
CUT = {
    "listed": ("_z@4 _z@8 _x@4 _x _third", "z@8 z@4 x@4 x third", {"z": "_z@8", "x": "_x@4", "third": "_third"}, {"z": "_z@4", "x": "_x", "third": "_third"}),
    "turned": ("_z@4 _z@8 _x@4 _x @z@4 _third", "x x@4 z@4 z@8 @z@4 third", {"z": "_z@4", "x": "_x", "third": "_third"}, {"z": "@z@4", "x": "_x", "third": "_third"}),
    "all": ("_z@4 @x@8 _w@@4 _third", None, {"z": "_z@4", "x": "@x@8", "w": "_w@@4", "third": "_third"}, {"z": "_z@4", "x": "@x@8", "w@": "_w@@4", "third": "_third"}),
    "all, two with one name": ("_z@8 _z@4 _third", None, None, {"z": "_z@4", "third": "_third"}),
}


def cut(item):
    """`--kill-at` gives several functions one name, and one of them counts."""
    root, what = item
    work = root / what.replace(" ", "-")
    work.mkdir()
    functions, listed, *wanted = CUT[what]
    functions = functions.split()
    (work / "all.s").write_text(".text\n.globl \"_begin@12\"\n\"_begin@12\": ret\n" + "".join(f'.globl "{f}"\n"{f}": movl ${i}, %eax\n ret\n' for i, f in enumerate(functions)))
    run(CLANG, "--target=i686-w64-mingw32", "-c", "all.s", "-o", "all.o", where=work)
    args = ["-m", "i386pe", "--shared", "-e", "_begin@12", "--kill-at", "all.o", "-o", "out.dll"]
    if listed:
        (work / "all.def").write_text("EXPORTS\n" + "\n".join(listed.split()) + "\n")
        args.append("all.def")
    makers = [("bald", "ld.lld", BALD / "ld.lld"), ("lean", "ld.lld", LEAN / "PeLinkMain"), ("bald", "ld", BALD / "ld"), ("lean", "ld", LEAN / "PeLinkMain")]
    makers.append(("lld", "ld.lld", LLD / "ld.lld"))
    # GNU ld leaves some names twice if more than two are the same.
    if (gnu := shutil.which(MACHINES["x86"][2])) and "turned" not in what:
        makers.append(("GNU", "ld", gnu))
    for name, called, linker in makers:
        program = work / name / called
        program.parent.mkdir(exist_ok=True)
        program.symlink_to(Path(linker).resolve())
        subprocess.run([program, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        where = f"{name} as {called}, names that --kill-at cuts, {what}"
        tied = called == "ld.lld" and not wanted[0]
        if (found := verdict(work, "out.dll", called, args)) != ("outside" if tied else "right"):
            ERRORS.append(f"{where}: {found}")
        data = (work / "out.dll").read_bytes()
        exports = exported(data)
        numbers = {n: struct.unpack_from("<I", data, at + 1)[0] for n, (_, at) in exports.items() if n != "begin"}
        expected = wanted[called == "ld"] or {"z": "_z@4", "third": "_third"}
        if name != "lld" and {n: functions[i] for n, i in numbers.items()} != expected:
            ERRORS.append(f"{where}: exports {numbers}")
        if tied:
            continue
        # A name must not lead to a third function, and must be there. GNU ld writes a checksum, and zero stands for none.
        checksum = struct.unpack_from("<I", data, 0x3C)[0] + 88
        cell, third = exports["z"][0], exports["third"][0]
        for change in ("leads elsewhere", "is lost"):
            made = bytearray(data)
            made[checksum:checksum + 4] = bytes(4)
            if change == "is lost":
                made = made.replace(b"\0third\0", b"\0thirt\0")
            else:
                made[cell:cell + 4] = made[third:third + 4]
            (work / "changed.dll").write_bytes(made)
            if "is not exported, or leads elsewhere" not in (lost := verdict(work, "changed.dll", called, args)) and "was not asked for" not in lost:
                ERRORS.append(f"{where}, an export that {change}: {lost}")


def sections(data):
    """The size, address, stored size and position of each section."""
    pe = struct.unpack_from("<I", data, 0x3C)[0]
    count, size = struct.unpack_from("<H", data, pe + 6)[0], struct.unpack_from("<H", data, pe + 20)[0]
    return [struct.unpack_from("<4I", data, pe + 24 + size + 40 * k + 8) for k in range(count)]


def exported(data):
    """The names that a file exports, each with the places in the file of its address and of what it leads to."""
    pe = struct.unpack_from("<I", data, 0x3C)[0]

    def at(rva):
        return next((rva - start + raw for length, start, _, raw in sections(data) if start <= rva < start + length), None)

    directories = pe + 24 + (112 if struct.unpack_from("<H", data, pe + 24)[0] == 0x20B else 96)
    names, addresses, listed, ordinals = struct.unpack_from("<4I", data, at(struct.unpack_from("<I", data, directories)[0]) + 24)
    found = {}
    for k in range(names):
        name = at(struct.unpack_from("<I", data, at(listed) + 4 * k)[0])
        cell = at(addresses) + 4 * struct.unpack_from("<H", data, at(ordinals) + 2 * k)[0]
        found[data[name:data.index(0, name)].decode()] = (cell, at(struct.unpack_from("<I", data, cell)[0]))
    return found


def late(work):
    """A library member that is loaded for a name which a later object defines."""
    sources = {"main.c": "extern int n; int start(void) { return n; }", "later.c": "int n = 7;", "member.c": "int n = 1; int more = 2;",
               "needs.c": "int n = 7; extern int more; int *use(void) { return &more; }"}
    for name, source in sources.items():
        (work / name).write_text(source)
        run(CLANG, "--target=x86_64-w64-mingw32", "-O1", "-c", name, "-o", name.replace(".c", ".o"), where=work)
    run(LLD / "lld-link", "/lib", "/machine:x64", "/out:member.lib", "member.o", where=work)
    for called in ("lld-link", "link", "ld.lld", "ld"):
        for last in ("later.o", "needs.o"):
            args = (["-m", "i386pep", "-e", "start", "-o", "out.exe"] if called.startswith("ld") else
                    ["/entry:start", "/subsystem:console", "/nodefaultlib", "/out:out.exe"])
            args += ["main.o", "member.lib", last]
            # GNU ld reads in order. With the other file, something else needs the member.
            wanted = "refused" if called == "ld" or last == "needs.o" else "right"
            for name, linker in (("bald", BALD / "ld.lld"), ("lean", LEAN / "PeLinkMain")):
                program = work / name / called
                program.parent.mkdir(exist_ok=True)
                program.unlink(missing_ok=True)
                program.symlink_to(Path(linker).resolve())
                made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL,
                                      stderr=subprocess.DEVNULL)
                found = verdict(work, "out.exe", called, args) if made.returncode == 0 else "refused"
                if found != wanted:
                    ERRORS.append(f"{name} as {called}, a definition in {last} after the library: {found}")


FALLBACKS = {
    # `A` can stand for `A2`, which nothing defines. A library that a member asks for brings `A` itself.
    "too early": ({"main.c": '#pragma comment(linker, "/alternatename:A=A2 /alternatename:B=B2")\n'
                             "int A(void); int B(void); int start(void) { return A() * 10 + B(); }",
                   "b.c": '#pragma comment(lib, "late.lib")\nint B2(void) { return 2; }', "a.c": "int A(void) { return 4; }"}, "b.o", "a.o"),
    # `A` stands for `A2` before the entry point is loaded, which brings a library with `A` itself.
    "too late": ({"main.c": '#pragma comment(linker, "/alternatename:A=A2")\nint A(void); int most(void) { return A(); }',
                  "b.c": '#pragma comment(lib, "late.lib")\nint most(void); int start(void) { return most(); }',
                  "c.c": "int A2(void) { return 2; }", "a.c": "int A(void) { return 4; }"}, "b.o c.o", "a.o"),
    # The library has the entry point itself.
    "for a name that waits": ({"main.c": '#pragma comment(linker, "/alternatename:start=other")\nint other(void) { return 2; }',
                               "b.c": "int start(void) { return 4; }", "a.c": "int unused(void) { return 1; }"}, "b.o", "a.o")}


def fallback(work, what):
    """Linkers must agree on when a fallback name is used."""
    sources, first, second = FALLBACKS[what]
    for name, source in sources.items():
        (work / name).write_text(source)
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", name, "-o", name.replace(".c", ".o"), where=work)
    run(AR, "rcs", "first.lib", *first.split(), where=work)
    run(AR, "rcs", "late.lib", *second.split(), where=work)
    args = ["/entry:start", "/subsystem:console", "/out:out.exe", "main.o", "first.lib"]
    for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link"), ("lean", LEAN / "PeLinkMain")):
        (work / name).mkdir()
        program = work / name / "lld-link"
        program.symlink_to(linker.resolve())
        (work / "out.exe").unlink(missing_ok=True)
        made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        result = verdict(work, "out.exe", "lld-link", args) if made.returncode == 0 else f"refused: {made.stdout.strip()}"
        if result != "right":
            ERRORS.append(f"{name}, a fallback that is used {what}: {result}")


# Which members of a library are loaded, in order: the code that uses names, more options, and the members with what each returns.
# LLD leaves a name undefined if only a chain of alternate names would help it, where Bald and `link.exe` follow the chain (LLD #159669).
ORDERS = {
    "an optional name before what a member needs": ("", "", "start _load_config_used two", False),
    "alternate names": ("aa zz", "aa=one zz=two", "one two", False),
    "alternate names by their own order": ("aa zz", "aa=two zz=one", "two one", False),
    "a chain after an alternate that is there": ("aa zz", "aa=mid mid=one zz=two", "two one", True),
    "two chains": ("aa zz", "aa=mid mid=one zz=nid nid=two", "one two", True),
    "a chain that ends at a member with an alternate of its own": ("aa", "aa=bb bb=cc cc=dd", "cc", True),
    "the same alternate twice": ("aa", "aa=cc aa=cc", "cc", False),
}


def ordered(work, what):
    """Linkers must load the same members in the same order."""
    uses, alternates, members, chain = ORDERS[what]
    known = {name: 0x51 + 3 * k for k, name in enumerate(("start", "one", "two", "cc", "dd", "_load_config_used"))}
    call = lambda names: " + ".join(f"{n}()" for n in names) or "0"
    declare = lambda names: "".join(f"int {n}(void); " for n in names)
    for name, number in known.items():
        needs = ["two"] if name == "start" else []
        body = f"int {name}(void) {{ return {number}; }}" if name != "_load_config_used" else CONFIG % name + f"int unused(void) {{ return {number}; }}"
        if name == "start":
            body = f"int start(void) {{ return two() ^ {number}; }}"
        (work / f"{name}.c").write_text(declare(needs) + body)
    used = uses.split()
    (work / "main.c").write_text(declare(used) + (f"int start(void) {{ return {call(used)}; }}" if used else "int idle(void) { return 1; }"))
    for name in ("main", *known):
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
    # `start` is in the library only if the program does not have it.
    run(AR, "rcs", "members.lib", *(f"{name}.o" for name in known if name != ("start" if used else "") and (name in members.split() or name != "_load_config_used")),
        where=work)
    args = ["/entry:start", "/subsystem:console", "/opt:noref", "/out:out.exe", "main.o", "members.lib", *(f"/alternatename:{a}" for a in alternates.split())]
    wanted = [known[name] for name in members.split()]
    for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link"), ("lean", LEAN / "PeLinkMain")):
        (work / name).mkdir()
        program = work / name / "lld-link"
        program.symlink_to(linker.resolve())
        (work / "out.exe").unlink(missing_ok=True)
        made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if made.returncode:
            if name != "lld" or not chain:
                ERRORS.append(f"{name}, {what}: refused")
            continue
        data = (work / "out.exe").read_bytes()
        # `mov eax, number` or `xor eax, number`.
        places = {number: min((at for at in (data.find(code + bytes([number, *end])) for code, end in ((b"\xb8", b"\0\0\0"), (b"\x83\xf0", b""))) if at >= 0), default=None)
                  for number in known.values()}
        found = sorted((number for number, at in places.items() if at is not None), key=places.get)
        if found != wanted:
            ERRORS.append(f"{name}, {what}: loaded {found} instead of {wanted}")
        result = verdict(work, "out.exe", "lld-link", args)
        if result != "right":
            ERRORS.append(f"{name}, {what}: {result}")


# Names that the linkers define themselves, and the styles and machines that have them.
OWN = [("ld.lld", "x64", n) for n in ("__ImageBase", "__image_base__", "__CTOR_LIST__", "__DTOR_LIST__", "__RUNTIME_PSEUDO_RELOC_LIST__",
                                      "__RUNTIME_PSEUDO_RELOC_LIST_END__")]
OWN += [("ld.lld", "x86", n) for n in ("___ImageBase", "___CTOR_LIST__", "___RUNTIME_PSEUDO_RELOC_LIST__")]
OWN += [("ld", "x64", n) for n in ("__CTOR_LIST__", "__DTOR_LIST__", "__RUNTIME_PSEUDO_RELOC_LIST__", "__RUNTIME_PSEUDO_RELOC_LIST_END__")]
OWN += [("ld", "x86", n) for n in ("___CTOR_LIST__", "___DTOR_LIST__", "___RUNTIME_PSEUDO_RELOC_LIST__")]
# GNU ld has these before it reads any file.
OWN += [("ld", *item) for item in (("x64", "__ImageBase"), ("x64", "__image_base__"), ("x86", "___ImageBase"), ("x86", "__image_base__"))]
OWN += [("lld-link", "x64", n) for n in ("__ImageBase", "__guard_flags", "__guard_fids_table", "__enclave_config")]
OWN += [("lld-link", "x86", n) for n in ("___ImageBase", "___guard_flags", "___safe_se_handler_table", "___safe_se_handler_count")]


def owned(item):
    """A file defines a name that the linker defines too. It is loaded from a library for it, unless the name is one of GNU ld's for the headers, and
    one of the two counts."""
    root, (called, machine, name) = item
    work = root / f"{called}-{machine}-{name}"
    work.mkdir()
    gnu, wide = called != "lld-link", machine == "x64"
    target = f"--target={MACHINES[machine][0]}-{'w64-mingw32' if gnu else 'pc-windows-msvc'}"
    start = "start" if wide else "_start"
    constructor = f'.section .ctors,"dw"\n.{"quad" if wide else "long"} {start}\n' if gnu else ""
    # Startup code uses both ends of the list of corrections. Other code can use only one.
    ends = ("LIST__", "LIST_END__")
    other = [name.replace(*(ends if ends[0] in name else ends[::-1]))] if "PSEUDO" in name else []
    for file, used in {"main": [name], "both": [name, *other]}.items():
        loads = "\n ".join(f"movabsq ${n}, %rax" if wide else f"movl ${n}, %eax" for n in used)
        (work / f"{file}.s").write_text(f".globl {start}\n.text\n{start}: {loads}\n ret\n")
    (work / "member.s").write_text(f".globl {name}\n.data\n{name}: .quad 0x1122334455667788\n{constructor}")
    for file in ("main", "both", "member"):
        run(CLANG, target, "-c", f"{file}.s", "-o", f"{file}.o", where=work)
    run(AR, "rcs", "member.lib", "member.o", where=work)
    for main, given in itertools.product(("main", "both") if other else ("main",), ("member.lib", "member.o")):
        args = (["-m", MACHINES[machine][1], "-e", start, "-o", "out.exe"] if gnu else
                ["/entry:start", "/subsystem:console", "/safeseh:no", "/out:out.exe"]) + [f"{main}.o", given]
        loaded = given == "member.o" or not (called == "ld" and re.search("(?i)image_?base", name))
        for maker, linker in (("other", Path(shutil.which(MACHINES[machine][2])) if called == "ld" else LLD / called), ("bald", BALD / called), ("lean", LEAN / "PeLinkMain")):
            program = work / maker / called
            program.parent.mkdir(exist_ok=True)
            program.unlink(missing_ok=True)
            program.symlink_to(linker.resolve())
            (work / "out.exe").unlink(missing_ok=True)
            made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            result = verdict(work, "out.exe", called, args) if made.returncode == 0 else f"refused: {made.stdout.strip()}"
            if result == "right" and (bytes.fromhex("8877665544332211") in (work / "out.exe").read_bytes()) != loaded:
                result = "without the file" if loaded else "with the file"
            if result != "right":
                ERRORS.append(f"{maker} as {called} {machine}, {name} in {given}: {result}")


def scripted(work, item):
    """A file defines a name that the linker gives a value, the bounds of sections or what the headers say. That value counts, and the claim is not about
    such a link. LLD has only four of these names."""
    called, name = item
    (work / "main.s").write_text(f".globl start\n.text\nstart: movabsq ${name}, %rax\n ret\n.data\n.quad 5\n.bss\n.quad 0\n")
    (work / "member.s").write_text(f'.globl {name}\n.section .own,"dw"\n{name}: .quad 0x1122334455667788\n')
    for file in ("main", "member"):
        run(CLANG, "--target=x86_64-w64-mingw32", "-c", f"{file}.s", "-o", f"{file}.o", where=work)
    args = ["-m", "i386pep", "-e", "start", "-o", "out.exe", "main.o", "member.o"]
    makers = {"theirs": Path(shutil.which(MACHINES["x64"][2])) if called == "ld" else LLD / called, "bald": BALD / called}
    values, own = {}, re.fullmatch("__(data|bss)_(start|end)__", name)
    for maker, linker in makers.items():
        (work / maker).mkdir()
        (work / maker / called).symlink_to(linker.resolve())
        run(work / maker / called, *args, where=work)
        found, expected = verdict(work, "out.exe", called, args), "outside" if called == "ld" or own else "right"
        made = (work / "out.exe").read_bytes()
        code = made.index(b"\x48\xb8", 0x200) + 2
        values[maker] = int.from_bytes(made[code:code + 8], "little")
        mine = 0x140000000 + next(start for length, start, _, raw in sections(made) if made[raw:raw + 8] == bytes.fromhex("8877665544332211"))
        if (values[maker] == mine) != (expected == "right"):
            ERRORS.append(f"{maker} as {called}, a file with {name}: means {values[maker]:#x}, and the file has it at {mine:#x}")
        if found != expected:
            ERRORS.append(f"{maker} as {called}, a file with {name}: {found}")


# How a DLL gets the absolute symbol `number`, whether it is above the base, and who then exports it. The others don't have it, or refuse.
NUMBERS = [(called, machine, how, value) for called in ("ld", "ld.lld") for machine in ("x64", "x86") for how in ("all", "listed") for value in (0x55, 0x10055555)]


def number(work, item):
    """A DLL exports an absolute symbol, whose value moves with the DLL then. The claim leaves that out, and still asks for all other DLLs."""
    called, machine, how, value = item
    decorated = "_" if machine == "x86" else ""
    (work / "a.s").write_text(f".globl {decorated}start, {decorated}number, {decorated}other\n.set {decorated}number, {value}\n.text\n{decorated}start: ret\n{decorated}other: ret\n")
    run(CLANG, f"--target={MACHINES[machine][0]}-w64-mingw32", "-c", "a.s", "-o", "a.o", where=work)
    (work / "a.def").write_text("EXPORTS\n number\n other\n")
    args = ["-m", MACHINES[machine][1], "--shared", "-e", f"{decorated}start", "--image-base", "0x10000000", "-o", "out.dll", "a.o", *(["a.def"] if how == "listed" else [])]
    reachable = value >= 0x10000000 or machine == "x86"
    names = {}
    for maker, linker in {"theirs": shutil.which(MACHINES[machine][2]) if called == "ld" else LLD / called, "bald": BALD / called, "lean": LEAN / "PeLinkMain"}.items():
        (work / maker).mkdir()
        (work / maker / called).symlink_to(Path(linker).resolve())
        made = subprocess.run([work / maker / called, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if made.returncode:
            names[maker] = "refused"
            continue
        names[maker] = set(exported((work / "out.dll").read_bytes()))
        found = verdict(work, "out.dll", called, args)
        expected = "outside" if reachable and (how == "listed" or called == "ld") else "right"
        # GNU ld exports a number below the base too, as an address before the DLL.
        if found != expected and not (maker == "theirs" and not reachable):
            ERRORS.append(f"{maker} as {called} {machine}, an exported number {value:#x}, {how}: {found} instead of {expected}")
    if reachable and names["bald"] != names["theirs"] or how == "all" and not isinstance(names["bald"], set):
        ERRORS.append(f"{called} {machine}, an exported number {value:#x}, {how}: {names}")


# What the files say about libraries, and whether `f` is found in `x.lib`. A ban counts from where it stands.
ASK, BAN = "/defaultlib:x.lib", "/nodefaultlib:x.lib"
BANS = {f"{ASK} | {BAN}": True, f"{BAN} | {ASK}": False, f"{ASK} {BAN}": True, f"{BAN} {ASK}": False, "/nodefaultlib:X | /defaultlib:x": False,
        f"/nodefaultlib:./x.lib | {ASK}": True, "/nodefaultlib:none.lib | /defaultlib:none.lib " + ASK: True,
        "/defaultlib:none.lib | /nodefaultlib:none.lib " + ASK: False, f"{ASK} /nodefaultlib": False}


def banned(work, said, found):
    """Linkers must agree on which of the libraries that files name are read."""
    (work / "x.c").write_text("int f(void) { return 1; }")
    names = ["main", "other"]
    for name, source, words in zip(names, ("int f(void); int start(void) { return f(); }", "int g(void) { return 1; }"), said.split(" | ") + [""]):
        (work / f"{name}.c").write_text(f'#pragma comment(linker, "{words}")\n{source}')
    for name in ("x", *names):
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
    run(AR, "rcs", "x.lib", "x.o", where=work)
    args = ["/entry:start", "/subsystem:console", "/out:out.exe", "main.o", "other.o"]
    for name, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link"), ("lean", LEAN / "PeLinkMain")):
        (work / name).mkdir()
        program = work / name / "lld-link"
        program.symlink_to(linker.resolve())
        made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        result = verdict(work, "out.exe", "lld-link", args) if made.returncode == 0 else "refused"
        if result != ("right" if found else "refused"):
            ERRORS.append(f"{name}, files that say {said}: {result}")


# The rules for copies of a COMDAT group, as `.section` spells them.
RULES = ["one_only", "discard", "same_size", "same_contents", "largest"]


def copies(item):
    """Linkers of a family must keep the same copy of a group, or all refuse the link. `extra` is another name in the same section."""
    work, i, kinds, extra, gnu = item
    work = work / f"{i}{'g' if gnu else ''}"
    work.mkdir()
    lines = ["int start(void); extern const char shared[]; int start(void) { return shared[0]; }"]
    (work / "main.c").write_text(lines[0])
    fills = [bytes([0xA0 + n]) * 8 for n in range(len(kinds))]
    for n, (rule, size) in enumerate(kinds):
        more = ".globl extra\\nextra:\\n" if extra else ""
        text = f'.section .rdata,\\"dr\\",{rule},shared\\n.globl shared\\nshared:\\n.fill 8,1,{0xA0 + n}\\n{more}.fill {size - 8},1,{0xA0 + n}'
        (work / f"copy{n}.c").write_text(f'__asm__("{text}");\n')
    names = ["main", *(f"copy{n}" for n in range(len(kinds)))]
    for name in names:
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
    objects = [f"{name}.o" for name in names]
    called = "ld" if gnu else "lld-link"
    args = ["-e", "start", "-o", "out.exe", *objects] if gnu else ["/entry:start", "/subsystem:console", "/out:out.exe", *objects]
    found = {}
    for name, linker in (("ld", shutil.which(MACHINES["x64"][2])) if gnu else ("lld", LLD / "lld-link"), ("bald", BALD / called), ("lean", LEAN / "PeLinkMain")):
        (work / name).mkdir()
        program = work / name / called
        program.symlink_to(Path(linker).resolve())
        (work / "out.exe").unlink(missing_ok=True)
        made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        found[name] = "refused"
        if made.returncode == 0:
            data = (work / "out.exe").read_bytes()
            found[name] = [n for n, fill in enumerate(fills) if fill in data]
            if (result := verdict(work, "out.exe", called, args)) != "right":
                ERRORS.append(f"{name} as {called}, copies {kinds}: {result}")
    if len({str(x) for x in found.values()}) > 1:
        ERRORS.append(f"copies {kinds}{' with another name' if extra else ''}, as {called}: {found}")


def copied():
    """All pairs, and three copies of different sizes where rules mix."""
    all_ = [(rule, size) for rule in RULES for size in (8, 16)]
    some = [x for x in all_ if x[0] in ("discard", "largest")]
    threes = [tuple(zip(rules, sizes)) for rules in itertools.product(("discard", "largest"), repeat=3) if len(set(rules)) > 1
              for sizes in itertools.permutations((8, 16, 24))]
    return [((a, b), False) for a in all_ for b in all_] + [((a, b), True) for a in some for b in some] + [(x, False) for x in threes]


# Directories, thread-local data and resources that linkers treat in ways of their own.
LOCALS = """
int volatile moves = 5;
extern unsigned _tls_index;
__declspec(thread) int here = 9;
int start(void) { return here++ + moves; }
"""
INDEX = "unsigned _tls_index;"
DESCRIBED = """
#pragma section(".tls", read, write)
#pragma section(".tls$ZZZ", read, write)
__declspec(allocate(".tls")) char tls_start[4] = {42};
__declspec(allocate(".tls$ZZZ")) char tls_end = 0;
unsigned _tls_index;
const struct { const void *x[4]; unsigned a, b; } _tls_used = {{tls_start, &tls_end, &_tls_index, 0}, 0, 0};
"""
CONFIG = "const struct { unsigned size, a[80]; } %s = {112};\n"
PLAIN = "int start(void) { return 3; }"
WEAK = '__asm__(".weak _load_config_used\\n.set _load_config_used, other");'
# The files that are linked, those that are only in a library, the options, the names that the link is made under, and the directories that the
# file has. LLD gets thread-local data wrong that `/merge` moves: this shows that the claim refuses a file whose offsets count from the section.
DIRECTORIES = {
    "thread-local data": ({"main.c": LOCALS, "described.c": DESCRIBED}, {}, [], ("lld-link", "link", "ld.lld", "ld"), {9}),
    "thread-local data that a library describes": ({"main.c": LOCALS}, {"described.c": DESCRIBED}, [], ("lld-link", "link", "ld.lld", "ld"), {9}),
    # Such programs can't use the data. In the second, nothing asks for the library member with the directory.
    "thread-local data without a directory": ({"main.c": LOCALS, "index.c": INDEX}, {}, [], ("lld-link", "link", "ld.lld", "ld"), set()),
    "thread-local data that nothing asks a library to describe": ({"main.c": LOCALS, "index.c": INDEX}, {"described.c": DESCRIBED.replace(INDEX, "extern " + INDEX)},
                                                                  [], ("lld-link", "link", "ld.lld", "ld"), set()),
    "merged thread-local data": ({"main.c": LOCALS, "described.c": DESCRIBED}, {}, ["/merge:.tls=.data"], ("lld-link", "link"), {9}),
    "a load configuration": ({"main.c": PLAIN, "config.c": CONFIG % "_load_config_used"}, {}, [], ("lld-link", "link", "ld.lld"), {10}),
    "a load configuration under GNU ld's name": ({"main.c": PLAIN, "config.c": CONFIG % "_load_config_used"}, {}, [], ("ld",), set()),
    "a weak load configuration": ({"main.c": PLAIN, "config.c": CONFIG % "other" + WEAK}, {}, [], ("lld-link", "link", "ld.lld"), set()),
}


SAFE = ".def @feat.00; .scl 3; .type 0; .endef\n.globl @feat.00\n.set @feat.00, 1\n"
# Load configurations of i386: with the list of handlers, with none, and one that is older than the list.
LISTS = {"list": (72, ".long ___safe_se_handler_table, ___safe_se_handler_count"), "none": (72, ".long 0, 0"), "old": (64, "")}


def handlers(work):
    """Windows allows every exception handler if the load configuration has no list. If it has one, the handlers must be there."""
    (work / "main.s").write_text(SAFE + ".def _handler; .scl 2; .type 32; .endef\n.globl _handler, _start\n.text\n_handler: movl $1, %eax\n ret\n"
                                 ".safeseh _handler\n_start: movl $_handler, %eax\n movl $_other, %eax\n ret\n_other: ret\n")
    # The same code, but `other` is a handler too.
    (work / "both.s").write_text((work / "main.s").read_text() + ".def _other; .scl 3; .type 32; .endef\n.safeseh _other\n")
    for name, (size, fields) in LISTS.items():
        (work / f"{name}.s").write_text(f'{SAFE}.section .rdata,"dr"\n.p2align 2\n.globl __load_config_used\n__load_config_used: .long {size}\n.zero 60\n{fields}\n')
    for name in ("main", "both", *LISTS):
        run(CLANG, "--target=i686-pc-windows-msvc", "-c", f"{name}.s", "-o", f"{name}.o", where=work)
    for name in LISTS:
        args = ["/entry:start", "/subsystem:console", "/nodefaultlib", "/out:out.exe", "main.o", f"{name}.o"]
        for maker, linker in (("lld", LLD / "lld-link"), ("bald", BALD / "lld-link"), ("lean", LEAN / "PeLinkMain")):
            program = work / maker / "lld-link"
            program.parent.mkdir(exist_ok=True)
            program.unlink(missing_ok=True)
            program.symlink_to(Path(linker).resolve())
            subprocess.run([program, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
            if (result := verdict(work, "out.exe", "lld-link", args)) != "right":
                ERRORS.append(f"{maker}, a load configuration, {name}: {result}")
            if name == "list":
                # The list has one handler and lacks the other.
                if "exception handler" not in (result := verdict(work, "out.exe", "lld-link", [a.replace("main.o", "both.o") for a in args])):
                    ERRORS.append(f"{maker}, a list that lacks a handler: {result}")
            if maker != "lean" and name == "list":
                # Without `/safeseh` the list is empty.
                subprocess.run([program, "/safeseh:no", *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
                if "exception handler" not in (result := verdict(work, "out.exe", "lld-link", args)):
                    ERRORS.append(f"{maker}, a list without the handler: {result}")


def templates(work):
    """A program's own `_tls_used` that leaves out thread-local data, or has none."""
    # The end is in `.tls$M`, so that a section can be behind it.
    end = DESCRIBED.replace(".tls$ZZZ", ".tls$M")
    behind = '#pragma section(".tls$Z", read, write)\n__declspec(allocate(".tls$Z")) char behind[64] = {1};\n'
    none = "unsigned _tls_index;\nconst struct { const void *x[4]; unsigned a, b; } _tls_used = {{0, 0, &_tls_index, 0}, 0, 0};\n"
    for name, source in {"main": LOCALS, "end": end, "behind": end + behind, "none": none}.items():
        (work / f"{name}.c").write_text(source)
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-c", f"{name}.c", "-o", f"{name}.o", where=work)
    # The same program, but its variable is behind the end.
    moved = (work / "main.o").read_bytes()
    assert b".tls$\0\0\0" in moved
    (work / "moved.o").write_bytes(moved.replace(b".tls$\0\0\0", b".tls$Z\0\0"))
    options = ["/entry:start", "/subsystem:console", "/nodefaultlib", "/include:behind", "/out:out.exe"]

    def link(linker, *files):
        subprocess.run([linker, *(o for o in options if "behind.o" in files or "behind" not in o), *files], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})

    def check(what, wanted, files, left=0):
        args = [*(o for o in options if "behind.o" in files or "behind" not in o), *files]
        result = verdict(work, "out.exe", "lld-link", args, left)
        if result != wanted and not (wanted == "wrong" and result.startswith("wrong: ")):
            ERRORS.append(f"{what}: {result}")

    for linker in LLD / "lld-link", BALD / "lld-link":
        link(linker, "main.o", "end.o")
        check(f"{linker}, a template with another end", "right", ["main.o", "end.o"])
        # What is left out follows from the inputs, not from the file.
        link(linker, "moved.o", "end.o")
        check(f"{linker}, a variable behind the template", "right", ["moved.o", "end.o"], 1)
        check(f"{linker}, a variable that was moved behind the template", "wrong", ["main.o", "end.o"])
        link(linker, "main.o", "behind.o")
        check(f"{linker}, a template that leaves out data", "right", ["main.o", "behind.o"], 1)
        link(linker, "main.o", "none.o")
        check(f"{linker}, no template", "outside", ["main.o", "none.o"])
    # `.tls.NAME` goes behind the end, or into a section of its own under GNU ld's name.
    (work / "dot.s").write_text('.section .tls.far,"dw"\n.p2align 6\nfar: .long 7\n.text\n.globl start\nstart: movl $far@SECREL32, %eax\n movl _tls_index(%rip), %ecx\n ret\n')
    run(CLANG, "--target=x86_64-w64-mingw32", "-c", "dot.s", "-o", "dot.o", where=work)
    for called, linker, left in (("ld.lld", LLD / "ld.lld", 1), ("ld.lld", BALD / "ld.lld", 1), ("ld", BALD / "ld.lld", 0)):
        args = ["-m", "i386pep", "-e", "start", "-o", "out.exe", "dot.o", "end.o"]
        program = work / called
        program.unlink(missing_ok=True)
        program.symlink_to(Path(linker).resolve())
        subprocess.run([program, *args], cwd=work, check=True, env={**os.environ, "BALD_CACHE": "0"})
        if (result := verdict(work, "out.exe", called, args, left)) != "right":
            ERRORS.append(f"{linker} as {called}, .tls.far: {result}")


def directories(work, what):
    """Bald and the Lean linker must write the directories that the claim wants, and LLD too, except for merged thread-local data."""
    sources, spare, more, names, wanted = DIRECTORIES[what]
    for name, source in (sources | spare).items():
        (work / name).write_text(source)
        run(CLANG, "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-c", name, "-o", name.replace(".c", ".o"), where=work)
    files = [name.replace(".c", ".o") for name in sources]
    if spare:
        run(AR, "rcs", "spare.lib", *(name.replace(".c", ".o") for name in spare), where=work)
        files.append("spare.lib")
    for called in names:
        args = (["-m", "i386pep", "-e", "start", "-o", "out.exe"] if called.startswith("ld") else
                ["/entry:start", "/subsystem:console", "/nodefaultlib", "/out:out.exe"]) + more + files
        makers = {"bald": BALD / "ld.lld", "lean": LEAN / "PeLinkMain", **({"lld": LLD / called} if called in ("lld-link", "ld.lld") else {})}
        for maker, linker in makers.items():
            program = work / maker / called
            program.parent.mkdir(exist_ok=True)
            program.symlink_to(Path(linker).resolve())
            (work / "out.exe").unlink(missing_ok=True)
            made = subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, text=True, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            result = verdict(work, "out.exe", called, args) if made.returncode == 0 else f"refused: {made.stdout.strip()}"
            if maker == "lld" and more:
                if not result.startswith("wrong"):
                    ERRORS.append(f"lld as {called}, {what}: the offsets count from the section, and the file is {result}")
                continue
            if result == "right":
                raw = (work / "out.exe").read_bytes()
                table = int.from_bytes(raw[60:64], "little") + 24 + 112
                found = {i for i in (9, 10) if any(raw[table + 8 * i:table + 8 * i + 4])}
                # The Lean linker writes any load configuration that has a name. The claim leaves that open.
                if found != wanted and (maker != "lean" or found != {10}):
                    result = f"with the directories {found}"
            if result != "right":
                ERRORS.append(f"{maker} as {called}, {what}: {result}")


# Two resource files, a change to the object of the second, and the names under which they can be linked.
RESOURCES = {
    # GNU ld joins blocks of strings, and LLD's name refuses two with one number.
    "strings": ('STRINGTABLE { 1, "one" }\n7 RCDATA { "seven" }', 'STRINGTABLE { 2, "two" }\n8 RCDATA { "eight" }', None, {"ld"}),
    "equal strings": ('STRINGTABLE { 1, "one" }\n7 RCDATA { "seven" }', 'STRINGTABLE { 1, "one" }\n8 RCDATA { "eight" }', None, {"ld"}),
    "different strings": ('STRINGTABLE { 1, "one" }\n7 RCDATA { "seven" }', 'STRINGTABLE { 1, "two" }\n8 RCDATA { "eight" }', None, set()),
    # windres writes no names in lower case and no code pages.
    "names that differ in case": ('beta RCDATA { "x" }', 'beta RCDATA { "z" }', ("BETA".encode("utf-16-le"), "Beta".encode("utf-16-le")), {"ld", "ld.lld"}),
    "a code page": ('7 RCDATA { "seven" }', '8 RCDATA { "eight" }', (struct.pack("<II", 5, 0), struct.pack("<II", 5, 1252)), {"ld", "ld.lld"})}


def resources(work, what):
    """Resources of two files that need more than to be put into one tree."""
    one, two, change, wanted = RESOURCES[what]
    (work / "main.c").write_text(PLAIN)
    run(CLANG, "--target=x86_64-w64-mingw32", "-O1", "-c", "main.c", "-o", "main.o", where=work)
    for name, source in (("one", one), ("two", two)):
        (work / f"{name}.rc").write_text(source)
        run("x86_64-w64-mingw32-windres", f"{name}.rc", f"{name}.o", where=work)
    if change:
        raw = (work / "two.o").read_bytes()
        assert raw.count(change[0]) == 1
        (work / "two.o").write_bytes(raw.replace(*change))
    args = ["-m", "i386pep", "-e", "start", "-o", "out.exe", "main.o", "one.o", "two.o"]

    def link(called, maker, args):
        (work / "out.exe").unlink(missing_ok=True)
        program = work / called
        if maker == "bald":
            program.unlink(missing_ok=True)
            program.symlink_to((BALD / "ld.lld").resolve())
        made = subprocess.run([program if maker == "bald" else LLD / "ld.lld" if called == "ld.lld" else MACHINES["x64"][2], *args], cwd=work,
                              env={**os.environ, "BALD_CACHE": "0"}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        return made.returncode == 0

    for called in ("ld", "ld.lld"):
        for maker in ("bald", "other"):
            result = verdict(work, "out.exe", called, args) if link(called, maker, args) else "refused"
            # GNU ld goes on after different strings with one number, and puts names in an order that hides one from Windows.
            if maker == "other" and called == "ld" and what in ("different strings", "names that differ in case") and result.startswith("wrong"):
                continue
            if result != ("right" if called in wanted else "refused"):
                ERRORS.append(f"{maker} as {called}, {what}: {result}")
    # The claim refuses a file with the strings of one input, and under GNU ld's name one without the code page.
    if what == "strings":
        assert link("ld", "bald", args[:-1])
        wrong = verdict(work, "out.exe", "ld", args)
    elif what == "a code page":
        assert link("ld.lld", "bald", args)
        wrong = verdict(work, "out.exe", "ld", args)
    else:
        return
    if "resources are not those" not in wrong:
        ERRORS.append(f"{what} that are lost: {wrong}")


def member(section, group, value):
    """A section of four bytes, alone or in a group."""
    name = group or "plain"
    return (f'.section {section},"dr"' + (f",discard,{group}\n.globl {group}\n{group}:" if group else "\n") + f" .long {value}\n")


LISTED = "".join(member(".fuzz$b", n, v) for n, v in (("a1", 0x11), ("a2", 0x12))), "".join(member(".fuzz$b", n, v) for n, v in (("b1", 0x21), ("b2", 0x22)))
# Order files, and what comes of them. LLD numbers a name by those before it: the last line of a name counts, and the next can get the same number.
ORDER_FILES = {"none": ("", [0x11, 0x12, 0x21, 0x22]), "two": ("b2\na2\n", [0x22, 0x12, 0x11, 0x21]), "twice": ("b2\na2\nb2\na1\n", [0x12, 0x11, 0x22, 0x21]),
         "others": ("# b2\nstart\nnone\n  b1\n\na2\n", [0x21, 0x12, 0x11, 0x22])}
# Thread-local data of GNU ld, whose script has only the first of these ahead of the others.
LAST = [(".tls$b", 5), (".tls$ZZZ", 4), (".tls$", 3), (".tls", 2), (".tls$AAA", 1)]


def sequence(work):
    """Linkers must have the sections of a table in the order that a file or a script gives, and no other order is right.
    Code refers to one of the sections, so that the claim looks for the table."""
    def link(maker, called, args):
        program = work / f"{maker}-{called}"
        program.mkdir(exist_ok=True)
        program /= called
        program.unlink(missing_ok=True)
        linker = {"lld": LLD / called, "gnu": Path(shutil.which(MACHINES["x64"][2]) or "none"), "bald": BALD / (called if called == "lld-link" else "ld.lld"),
                  "lean": LEAN / "PeLinkMain"}[maker]
        program.symlink_to(linker.resolve())
        (work / "out.exe").unlink(missing_ok=True)
        subprocess.run([program, *args], cwd=work, env={**os.environ, "BALD_CACHE": "0"}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)

    def expect(what, called, args, values):
        found = (work / "out.exe").read_bytes()
        at = found.find(struct.pack(f"<{len(values)}I", *values)) >= 0
        result = verdict(work, "out.exe", called, args)
        if not at or result != "right":
            ERRORS.append(f"{what}: {result}{'' if at else ', another order'}")

    for machine in ("x64", "x86"):
        # The names in the file lack the underscore of i386.
        under = "_" if machine == "x86" else ""
        for name, source in zip("ab", LISTED):
            (work / f"{name}.s").write_text(re.sub(r"\b([ab][12])\b", under + r"\1", source) + (f".globl {under}start\n.text\n{under}start: ret\n.rva {under}a1\n" if name == "a" else ""))
            run(CLANG, f"--target={MACHINES[machine][0]}-pc-windows-msvc", "-c", f"{name}.s", "-o", f"{name}.o", where=work)
        args = ["/entry:start", "/subsystem:console", "/safeseh:no", "/opt:noref", "/out:out.exe", "a.o", "b.o"]
        for what, (names, _) in ORDER_FILES.items():
            (work / f"{what}.txt").write_text(names)
        for what, (_, values) in ORDER_FILES.items():
            given = [f"/order:@{what}.txt", *args]
            # The Lean linker takes no order file.
            for maker in ("lld", "bald"):
                link(maker, "lld-link", given)
                expect(f"{maker} {machine}, order file {what}", "lld-link", given, values)
            for other in ORDER_FILES:
                if other != what and "(from the table .fuzz)" not in (wrong := verdict(work, "out.exe", "lld-link", [f"/order:@{other}.txt", *args])):
                    ERRORS.append(f"{machine}, the order {what} instead of {other}: {wrong}")
    (work / "t.s").write_text(".globl start\n.text\nstart: ret\n.rva data\n.data\n" +
                              "".join(f'.section {name},"dw"\n{"data: " if name == ".tls" else ""}.long {value}\n' for name, value in LAST))
    run(CLANG, "--target=x86_64-w64-mingw32", "-c", "t.s", "-o", "t.o", where=work)
    args = ["-m", "i386pep", "-e", "start", "-o", "out.exe", "t.o"]
    for maker, called in (("gnu", "ld"), ("bald", "ld"), ("lean", "ld"), ("bald", "ld.lld"), ("lld", "ld.lld"), ("lean", "ld.lld")):
        if maker == "gnu" and not shutil.which(MACHINES["x64"][2]):
            continue
        link(maker, called, args)
        first = called == "ld"
        expect(f"{maker} as {called}, .tls$AAA", called, args, [1, 2, 3, 4, 5] if first else [2, 3, 1, 4, 5])
        other = "ld.lld" if first else "ld"
        if "(from the table .tls)" not in (wrong := verdict(work, "out.exe", other, args)):
            ERRORS.append(f"the thread-local data of {called} as that of {other}: {wrong}")
    # A table with one part of other attributes. GNU ld goes by the name alone, and LLD puts that part elsewhere. The claim asks for executable
    # and discardable parts only if something refers to them, and has to look for the writable one.
    for what, flags in (("executable", "xr"), ("discardable", "drD"), ("writable", "dw")):
        for style, target in (("msvc", "x86_64-pc-windows-msvc"), ("gnu", "x86_64-w64-mingw32")):
            for name, parts in (("whole", "abc"), ("part", "ac")):
                (work / f"{style}-{name}.s").write_text(".globl start\n.text\nstart: ret\n.rva sa\n" + (".rva sb\n" if flags != "dw" else "") + ".section .rdata,\"dr\"\n.long 9\n" + "".join(
                    f'.section .fuzz${c},"{flags if c == "b" else "dr"}"\ns{c}: .long {ord(c)}\n' for c in parts))
                run(CLANG, f"--target={target}", "-c", f"{style}-{name}.s", "-o", f"{style}-{name}.o", where=work)
        windows = ["/entry:start", "/subsystem:console", "/opt:noref", "/out:out.exe"]
        gnu = ["-m", "i386pep", "-e", "start", "-o", "out.exe"]
        apart, along = list(b"ac"), list(b"abc")
        for maker, called, args, values in (
                ("lld", "lld-link", windows, apart), ("bald", "lld-link", windows, apart), ("lld", "ld.lld", gnu, apart), ("bald", "ld.lld", gnu, apart),
                ("lld", "lld-link", [*windows, "/merge:.fuzz=.rdata"], apart), ("bald", "lld-link", [*windows, "/merge:.fuzz=.rdata"], apart),
                ("gnu", "ld", gnu, along), ("bald", "ld", gnu, along)):
            if maker == "gnu" and not shutil.which(MACHINES["x64"][2]):
                continue
            style = "gnu" if args is gnu else "msvc"
            link(maker, called, [*args, f"{style}-whole.o"])
            expect(f"{maker} as {called}, {what} part, {args[-1]}", called, [*args, f"{style}-whole.o"], values)
            if args is gnu:
                other = "ld" if values is apart else "ld.lld"
                if not (wrong := verdict(work, "out.exe", other, [*args, "gnu-whole.o"])).startswith("wrong"):
                    ERRORS.append(f"the table with the {what} part by {called} as that of {other}: {wrong}")
            elif flags == "dw":
                link(maker, called, [*args, f"{style}-part.o"])
                if not (wrong := verdict(work, "out.exe", called, [*args, f"{style}-whole.o"])).startswith("wrong"):
                    ERRORS.append(f"the table without the {what} part by {maker} as {called}: {wrong}")


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    with tempfile.TemporaryDirectory() as directory:
        root = Path(os.environ.get("PE_LINK_CLAIM_KEEP") or directory)
        root.mkdir(exist_ok=True)
        (root / "damage").mkdir()
        damage(root / "damage")
        (root / "late").mkdir()
        late(root / "late")
        (root / "cut").mkdir()
        for what in CUT:
            cut((root / "cut", what))
        for machine in MACHINES:
            (root / f"hint-{machine}").mkdir()
            hinted(root / f"hint-{machine}", machine)
            (root / f"unnamed-{machine}").mkdir()
            unnamed(root / f"unnamed-{machine}", machine)
        for machine in ("x64", "x86"):
            (root / f"shared-{machine}").mkdir()
            shared(root / f"shared-{machine}", machine)
        for i, what in enumerate(FALLBACKS):
            (root / f"fallback{i}").mkdir()
            fallback(root / f"fallback{i}", what)
        for i, what in enumerate(ORDERS):
            (root / f"order{i}").mkdir()
            ordered(root / f"order{i}", what)
        for i, (said, found) in enumerate(BANS.items()):
            (root / f"ban{i}").mkdir()
            banned(root / f"ban{i}", said, found)
        for i, what in enumerate(DIRECTORIES):
            (root / f"directories{i}").mkdir()
            directories(root / f"directories{i}", what)
        (root / "sequence").mkdir()
        sequence(root / "sequence")
        (root / "handlers").mkdir()
        handlers(root / "handlers")
        (root / "templates").mkdir()
        templates(root / "templates")
        for i, what in enumerate(RESOURCES):
            (root / f"resources{i}").mkdir()
            resources(root / f"resources{i}", what)
        (root / "own").mkdir()
        for i, what in enumerate(NUMBERS):
            (root / f"number{i}").mkdir()
            number(root / f"number{i}", what)
        for called in ("ld", "ld.lld"):
            for name in ("__bss_start__", "__data_end__", "__subsystem__", "__section_alignment__", "__dll__"):
                (root / f"scripted-{called}-{name}").mkdir()
                scripted(root / f"scripted-{called}-{name}", (called, name))
        (root / "copies").mkdir()
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(copies, ((root / "copies", i, kinds, extra, gnu) for gnu in (False, True) for i, (kinds, extra) in enumerate(copied()))))
            list(pool.map(owned, ((root / "own", item) for item in OWN)))
            found = list(pool.map(one, ((root, seed) for seed in range(first, first + count))))
    for called in sorted({f[0] for f in found}):
        print(f"{called}: {dict(Counter(f[2] for f in found if f[0] == called))}")
    if sum(f[2] == "right" for f in found) < count // 3:
        ERRORS.append("too few links succeed")
    if ERRORS:
        sys.exit("\n".join(ERRORS) + f"\n{len(ERRORS)} errors")


if __name__ == "__main__":
    main()
