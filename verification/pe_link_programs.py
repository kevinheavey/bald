#!/usr/bin/env python3
"""Link a corpus of Windows programs with several linkers and compare runs.

Clang and MinGW GCC print the link command they would run. Each linker gets
exactly that command, and the programs must then behave the same under Wine.

With --keep, the files stay in DIR/CASE. Objects are there and each linker's
output is in DIR/CASE/LINKER, along with `links.json`. It lists the commands,
to be run in that directory with the linker in place of the first word.

The Lean linker, PeLinkMain, is tested when LEAN_PATH names the directory with
the compiled modules, on every case.

With --vary, LLD and Bald link programs of the corpus with random options. With
LEAN_PATH too, PeLinkRuntimeReplay must accept the files.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from dataclasses import dataclass, field, replace
import json
import os
from pathlib import Path
import random
import shlex
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
SOURCES = Path(__file__).resolve().with_suffix("")
sys.path.insert(0, str(ROOT / "scripts"))
import arm64_windows  # noqa: E402
import pe_msvc_libraries  # noqa: E402
from reference_lld import reference_lld_dir  # noqa: E402

GCC = "x86_64-w64-mingw32-gcc"
GXX = "x86_64-w64-mingw32-g++"
POSIX = "x86_64-w64-mingw32-g++-posix"
GCC32 = "i686-w64-mingw32-gcc"
GXX32 = "i686-w64-mingw32-g++"
CLANG = "clang --target=x86_64-w64-mingw32 -fuse-ld=lld"
CLANGXX = "clang++ --target=x86_64-w64-mingw32 -fuse-ld=lld"
CLANG32 = "clang --target=i686-w64-mingw32 -fuse-ld=lld"
# Microsoft's runtime, for which pe_msvc_libraries.py stands in.
MSVCXX = "clang++ --target=x86_64-pc-windows-msvc -fuse-ld=lld -D_MT"
MSVC = "clang --target=x86_64-pc-windows-msvc -fuse-ld=lld -nostdlib"
MSVC32 = MSVC.replace("x86_64", "i686")
# LLVM-MinGW, which scripts/arm64_windows.py fetches, and Ubuntu's Clang.
ARM = "aarch64-w64-mingw32-clang -fuse-ld=lld"
ARMXX = "aarch64-w64-mingw32-clang++ -fuse-ld=lld"
ARMMSVC = "clang --target=aarch64-pc-windows-msvc -fuse-ld=lld -nostdlib"
WINDRES = "x86_64-w64-mingw32-windres"
ARMWINDRES = "aarch64-w64-mingw32-windres"
DLLTOOL = "llvm-dlltool -m"
# The names in a DLL do not have the size of the arguments.
DLLTOOL32 = "llvm-dlltool -m i386 -k"
# GNU ld for the target that -m names.
GNU = {"i386pep": "x86_64-w64-mingw32-ld", "i386pe": "i686-w64-mingw32-ld"}
# Bald has two layouts. By default it picks one by whether there is debug
# information, so each is asked for here.
BALD = ("bald", "incremental")
# Those that take after LLD, and all.
DRIVERS = ("lld", *BALD)
EVERYONE = (*DRIVERS, "gnu")

# GNU ld gives offsets in thread-local storage base relocations, which break
# them if the image moves.
REFUSED = {"threads": ("gnu",), "threads-i386": ("gnu",)}

# Options that must not change what a program does. Each group is used with
# the given chance, and one of its members is then picked.
VARIED = {
    "lld-link": [
        (.4, "/opt:ref", "/opt:noref", "/opt:ref,icf", "/opt:icf"), (.2, "/align:8192", "/align:65536"),
        (.2, "/filealign:4096"), (.2, "/dynamicbase:no", "/highentropyva:no", "/largeaddressaware"),
        (.2, "/merge:.rdata=.data", "/merge:.pdata=.rdata", "/merge:.xdata=.data", "/merge:.CRT=.rdata"),
        (.2, "/debug", "/debug:dwarf", "/debug:symtab"), (.2, "/release", "/brepro", "/build-id"),
        (.1, "/stack:0x200000,0x2000"), (.1, "/map"), (.1, "/lldmingw")],
    "ld": [
        (.3, "--gc-sections", "--no-gc-sections"), (.2, "-s", "-S"), (.2, "--file-alignment=4096", "--file-alignment=1024"),
        (.2, "--section-alignment=8192", "--section-alignment=65536"), (.2, "--dynamicbase", "--disable-dynamicbase"),
        (.1, "--no-insert-timestamp"), (.2, "--build-id"), (.1, "--no-seh"), (.1, "--stack=0x400000"),
        (.1, "--image-base=0x70000000", "--image-base=0x1000000"), (.1, "--icf=all", "--icf=safe"),
        (.1, "--nxcompat", "--disable-nxcompat"), (.1, "--Map=out.map"), (.1, "--export-all-symbols"),
        (.1, "--threads=2"), (.1, "--tsaware", "--disable-tsaware")],
}


@dataclass
class Case:
    name: str
    # Shell words run once in the case's directory. S/ is the source directory.
    compile: list
    # Driver commands run in each linker's directory, below the objects.
    link: list
    status: int = 0
    run: list = field(default_factory=lambda: ["out.exe"])
    linkers: tuple = EVERYONE
    # Lines the output must contain, where agreement alone would prove little.
    expect: tuple = ()
    # Picks random options for each link, if given.
    seed: int | None = None

    @property
    def arm64(self):
        return self.name.removesuffix(f"-{self.seed}").endswith("-arm64")  # --vary adds the seed.


def supported(compiler):
    """GNU ld has no ARM64 target here."""
    return DRIVERS if compiler in (ARM, ARMXX) else EVERYONE


def cases():

    def bare(cc, suffix):
        return [f"{cc} -O1 -c S/bare.c -o bare.{suffix}", f"{cc} -O1 -c S/bare_more.c -o more.{suffix}"]

    # Without a C runtime.
    answer = ("zeros 0", "inside 6", "zero 80", "one 123", "two 84", "one address 1", "picked 11", "maybe 5",
              "order 2", "thunk 1")
    yield Case("bare", bare(CLANG, "o"), [f"{CLANG} -nostdlib -Wl,-e,start ../bare.o ../more.o -lkernel32 -o out.exe"],
               7, expect=answer)
    yield Case("bare-gcc", bare(GCC, "o"), [f"{GCC} -nostdlib -Wl,-e,start ../bare.o ../more.o -lkernel32 -o out.exe"],
               7, expect=answer)
    yield Case("bare-arm64", bare(ARM, "o"), [f"{ARM} -nostdlib -Wl,-e,start ../bare.o ../more.o -lkernel32 -o out.exe"],
               7, linkers=DRIVERS, expect=answer)
    # The other command line, with short import records and .drectve options.
    for suffix, cc, machine in ("", MSVC, "i386:x86-64"), ("-arm64", ARMMSVC, "arm64"):
        kernel = [f"{DLLTOOL} {machine} -d S/kernel32.def -l kernel32.lib"]
        yield Case(f"bare-msvc{suffix}", kernel + bare(cc, "obj"),
                   [f"{cc} -Wl,-entry:start,-subsystem:console ../bare.obj ../more.obj ../kernel32.lib -o out.exe"],
                   7, linkers=DRIVERS, expect=answer)
        yield Case(f"bare-msvc-dll{suffix}", kernel + [f"{cc} -c S/bare_dll.c -o dll.obj", f"{cc} -c S/bare_user.c -o user.obj"],
                   [f"{cc} -shared -Wl,-entry:attach ../dll.obj ../kernel32.lib -o shared.dll",
                    f"{cc} -Wl,-entry:start,-subsystem:console ../user.obj shared.lib ../kernel32.lib -o out.exe"],
                   linkers=DRIVERS, expect=("attach", "level 3", "raised 7", "raised 21"))
    yield Case("bare-i386", bare(CLANG32, "o"),
               [f"{CLANG32} -nostdlib -Wl,-e,_start ../bare.o ../more.o -lkernel32 -o out.exe"], 7, expect=answer)
    yield Case("bare-i386-msvc", [f"{DLLTOOL32} -d S/kernel32-i386.def -l kernel32.lib"] + bare(MSVC32, "obj"),
               [f"{MSVC32} -Wl,-entry:start,-subsystem:console ../bare.obj ../more.obj ../kernel32.lib -o out.exe"],
               7, linkers=DRIVERS, expect=answer)

    # The C runtime.
    hello = [("gcc", GCC, "", ""), ("clang", CLANG, "", ""), ("optimized", GCC, "-O2", "-s"),
             ("collected", GCC, "-O2 -ffunction-sections -fdata-sections", "-Wl,--gc-sections -static"),
             ("debug", CLANG, "-g", ""), ("fixed", GCC, "", "-Wl,--disable-dynamicbase,--image-base,0x400000"),
             ("i386", GCC32, "-O1", ""), ("i386-clang", CLANG32, "", ""),
             ("i386-collected", GCC32, "-O2 -ffunction-sections -fdata-sections", "-Wl,--gc-sections -s -static"),
             ("i386-fixed", CLANG32, "-g", "-Wl,--disable-dynamicbase,--image-base,0x10000000"),
             ("arm64", ARM, "", ""), ("optimized-arm64", ARM, "-O2", "-s"),
             ("collected-arm64", ARM, "-O2 -ffunction-sections -fdata-sections", "-Wl,--gc-sections -static"),
             ("debug-arm64", ARM, "-g", ""), ("fixed-arm64", ARM, "", "-Wl,--disable-dynamicbase,--image-base,0x400000")]
    for name, cc, compile_, link in hello:
        yield Case(f"hello-{name}", [f"{cc} {compile_} -c S/hello.c -o hello.o"],
                   [f"{cc} {link} ../hello.o -lm -o out.exe"], 42, ["out.exe", "a", "b c"], linkers=supported(cc),
                   expect=("before", "3 arguments, last b c", "-3 0 2 5 9", "1.414214 1.000e+20 text 1234567890123",
                           "99999 0", "a word", "1 1", "out.exe", "leaving", "after"))
    for suffix, cc in ("", GCC), ("-i386", GCC32), ("-arm64", ARM):
        yield Case(f"wide-console{suffix}", [f"{cc} -municode -c S/wide.c -o wide.o"], [f"{cc} -municode ../wide.o -o out.exe"],
                   run=["out.exe", "\u03b1\u03b2"], linkers=supported(cc), expect=("2 0", "subsystem 3"))
        yield Case(f"wide-window{suffix}", [f"{cc} -municode -DGUI -c S/wide.c -o wide.o"],
                   [f"{cc} -municode -mwindows ../wide.o -o out.exe"], run=["out.exe", "word"], linkers=supported(cc),
                   expect=("1 1 word", "subsystem 2"))

    # Symbol resolution over objects and archives.
    parts = ["main", "strong", "weak", "deep", "unused"]
    for name, cc in ("gcc", GCC), ("clang", CLANG), ("i386", GCC32), ("arm64", ARM):
        compile_ = [f"{cc} -fcommon -c S/{'parts' if p == 'main' else 'parts_' + p}.c -o {p}.o" for p in parts]
        yield Case(f"archives-{name}", compile_ + ["llvm-ar rcs libone.a weak.o unused.o", "llvm-ar rcs libtwo.a deep.o"],
                   [f"{cc} ../main.o ../strong.o -L.. -Wl,--start-group -lone -ltwo -Wl,--end-group -o out.exe"],
                   linkers=supported(cc), expect=("1 4", "100", "absent", "101 1", "116"))

    for name, cc in ("gcc", GCC), ("i386", GCC32):
        yield Case(f"weak-calls-{name}", [f"{cc} -O2 -c S/weak_calls.c -o main.o", f"{cc} -O2 -c S/weak_calls_more.c -o more.o"],
                   [f"{cc} ../main.o ../more.o -o out.exe"], expect=("called 24", "jumped 9", "defined 0 1"))

    # Libraries. An import library is made by the linker under test.
    def library(name, cc, use="", link="", make="", linkers=None, expect=()):
        return Case(name, [f"{cc} -DBUILDING -c S/library.c -o library.o", f"{cc} {use} -c S/user.c -o user.o"],
                    [f"{cc} -shared ../library.o {make} -Wl,--out-implib,liblibrary.dll.a -o library.dll",
                     f"{cc} ../user.o {link or '-L. -llibrary'} -o out.exe"], linkers=linkers or supported(cc), expect=expect)

    shared = ("attach 10", "15", "116 1", "library 3 6", "41", "1")
    yield library("dll-gcc", GCC, expect=shared)
    yield library("dll-clang", CLANG, expect=shared)
    yield library("dll-auto-import", GCC, "-DPLAIN", expect=shared)
    yield library("dll-direct", GCC, link="library.dll", expect=shared)
    yield library("dll-i386", GCC32, expect=shared)
    yield library("dll-arm64", ARM, expect=shared)
    yield library("dll-auto-import-arm64", ARM, "-DPLAIN", expect=shared)
    for name, cc in ("dll-delayed", CLANG), ("dll-delayed-arm64", ARM):
        yield library(name, cc, "-DDELAYED", "-L. -llibrary -Wl,--delayload=library.dll -ldelayimp",
                      linkers=DRIVERS, expect=("loaded 0", "attach 10", "15", "loaded 1", "41", "1"))
    # Without dllexport or a list, MinGW linkers export every definition.
    yield Case("dll-export-all", [f"{GCC} -DPLAIN -c S/library.c -o library.o", f"{GCC} -c S/user.c -o user.o"],
               [f"{GCC} -shared ../library.o -Wl,--out-implib,liblibrary.dll.a -o library.dll",
                f"{GCC} ../user.o -L. -llibrary -o out.exe"], expect=shared)
    yield Case("dll-definitions", [f"{GCC} -c S/names.c -o names.o", f"{GCC} -c S/names_user.c -o user.o"],
               [f"{GCC} -shared ../names.o S/names.def -Wl,--out-implib,libnames.dll.a -o names.dll",
                f"{GCC} ../user.o -L. -lnames -o out.exe"], expect=("1 42 3 4", "1", "3", "1 1 1"))
    yield Case("dll-rebased", [f"{GCC} -DID=1 -c S/plugin.c -o one.o", f"{GCC} -DID=2 -c S/plugin.c -o two.o",
                               f"{GCC} -c S/plugins.c -o plugins.o"],
               [f"{GCC} -shared ../{n}.o -Wl,--image-base,0x10000000,--disable-dynamicbase -o {n}.dll" for n in ("one", "two")]
               + [f"{GCC} ../plugins.o -o out.exe"], 42, expect=("11 22", "21 42", "1 1"))

    # Other tables the loader reads.
    for suffix, clang, cc, windres in [("", CLANG, GCC, WINDRES), ("-i386", CLANG32, GCC32, WINDRES.replace("x86_64", "i686")),
                                       ("-arm64", ARM, ARM, ARMWINDRES)]:
        yield Case(f"threads{suffix}", [f"{clang} -c S/threads.c -o threads.o", f"{clang} -c S/threads_other.c -o other.o"],
                   [f"{clang} ../threads.o ../other.o -o out.exe"], linkers=supported(clang),
                   expect=("8142 1", "9142 1", "10142 1", "50 0 21", "shared 33", "1"))
        if cc != GCC32:
            yield Case(f"structured{suffix}", [f"{clang} -fms-extensions -O1 -c S/seh.c -o seh.o"], [f"{clang} ../seh.o -o out.exe"],
                       linkers=supported(clang), expect=("filter c0000005", "unwind 0", "unwind 1", "unwind 2", "caught c0000005",
                                                         "filter e0000001", "outer e0000001", "row 1 1"))
        yield Case(f"resources{suffix}", [f"{windres} S/resource.rc resource.o", f"{cc} -c S/resource.c -o main.o"],
                   [f"{cc} ../main.o ../resource.o -o out.exe"], linkers=supported(cc),
                   expect=("seven12", "by name", "a string", "1"))

    # Exceptions and unwinding.
    yield Case("frames", [f"{CLANG} -fms-extensions -O1 -c S/frames.c -o frames.o", f"{GCC} -O2 -c S/frames_more.c -o more.o"],
               [f"{CLANG} ../frames.o ../more.o -o out.exe"],
               expect=("in assembled", "in large", "in variable", "in vectors", "in main", "result 21",
                       "searched 1 unwound 1", "vectored 5", "resumed"))
    throws = ("leave one", "caught outer", "nested in it, caught tag 1", "elsewhere tag 2", "caught tag 2", "compared 3",
              "leave first member", "partial p", "kept 1.5", "same 1", "terminated")
    # Clang and GCC mark the shared parts of the C++ library differently.
    for name, cc, compile_, link in [("gcc", GXX, "-O2", ""), ("clang", CLANGXX, "-O2", ""), ("i386", GXX32, "-O2", ""),
                                     ("sections", GXX, "-O2 -ffunction-sections -fdata-sections", "-Wl,--gc-sections -s"),
                                     ("arm64", ARMXX, "-O2", "")]:
        yield Case(f"throws-{name}", [f"{cc} {compile_} -c S/{s}.cc -o {s}.o" for s in ("throws", "throws_more")],
                   [f"{GXX if cc == CLANGXX else cc} -static {link} ../throws.o ../throws_more.o -o out.exe"], 6,
                   linkers=supported(cc), expect=throws)
    # Microsoft's ABI. Merging must not hide the rows or add others.
    for name, link in [("", ""), ("-unused", ",-opt:noref"), ("-merged", ",-merge:.pdata=.rdata,-safeseh"),
                       ("-swallowed", ",-merge:.rdata=.pdata"), ("-arm64", ""), ("-merged-arm64", ",-merge:.pdata=.rdata")]:
        cc, machine = (ARMMSVC, "arm64") if name.endswith("-arm64") else (MSVC, "i386:x86-64")
        yield Case(f"cxx-msvc{name}",
                   [f"{DLLTOOL} {machine} -d S/{d}.def -l {d}.lib" for d in ("kernel32", "vcruntime140")]
                   + [f"{cc} -O1 -fexceptions -c S/cxx_msvc.cc -o main.obj"],
                   [f"{cc} -Wl,-entry:start,-subsystem:console{link} ../main.obj ../kernel32.lib ../vcruntime140.lib -o out.exe"],
                   4, linkers=DRIVERS,
                   expect=("inner 40", "leave 1", "caught 42", "kind 2", "derived 40", "again 5", "filter 9", "finally 1",
                           "except 9"))

    # C++.
    objects = ("a2 b3 c1 2", "25 0", "3 1", "2", "0", "unwind 0", "unwind 2", "error 17 17",
               "library caught from main", "9", "range", "+one", "+two", "+lazy", "-lazy", "-two", "-one")
    for name, cc, compile_, link in [
            ("gcc", GXX, "", ""), ("optimized", GXX, "-O2", ""), ("static", GXX, "-O2", "-static"),
            ("clang", CLANGXX, "-O1", ""), ("i386", GXX32, "-O1", ""), ("i386-static", GXX32, "-O1", "-static"),
            ("arm64", ARMXX, "-O2", "-static"), ("collected-arm64", ARMXX, "-ffunction-sections -fdata-sections",
                                                 "-static -Wl,--gc-sections -s"), ("shared-arm64", ARMXX, "", ""),
            ("sections", GXX, "-ffunction-sections -fdata-sections", "-Wl,--gc-sections -s")]:
        yield Case(f"cxx-{name}", [f"{cc} {compile_} -c S/{s}.cc -o {s}.o" for s in ("objects", "objects_main")],
                   [f"{cc} {link} ../objects.o ../objects_main.o -o out.exe"], 3, expect=objects,
                   # libstdc++'s headers name a function that its i386 library
                   # misspells. Only GNU ld ignores a name without relocations.
                   linkers=(*BALD, "gnu") if "i386" in name else supported(cc))
    for name, cc in ("gcc", GXX), ("clang", CLANGXX), ("arm64", ARMXX), ("i386", GXX32):
        yield Case(f"cxx-dll-{name}", [f"{cc} -DBUILDING -c S/objects.cc -o objects.o",
                                      f"{cc} -DAPART -c S/objects_main.cc -o main.o"],
                   [f"{cc} -shared ../objects.o -Wl,--out-implib,libobjects.dll.a -o objects.dll",
                    f"{cc} ../main.o -L. -lobjects -o out.exe"], 3, expect=objects,
                   linkers=(*BALD, "gnu") if name == "i386" else supported(cc))
    for name, cc, link in ("shared", POSIX, ""), ("static", POSIX, "-static"), ("static-arm64", ARMXX, "-static"):
        yield Case(f"cxx-threads-{name}", [f"{cc} -O1 -c S/workers.cc -o workers.o"],
                   [f"{cc} {link} ../workers.o -o out.exe"], linkers=supported(cc), expect=("10 unset 4", "moved"))

    # Microsoft's C++ runtime.
    for name, compile_, link in [("plain", "", ""), ("optimized", "-O2 -ffunction-sections", "-Wl,-opt:ref"),
                                 ("debug", "-g", "-Wl,-debug"), ("fixed", "-O1", "-Wl,-fixed")]:
        yield Case(f"microsoft-{name}", [f"{MSVCXX} {compile_} -c S/microsoft.cc -o main.obj"],
                   [f"{MSVCXX} {link} ../main.obj -lkernel32 -o out.exe"], 5, ["out.exe", "a", "b"], linkers=DRIVERS,
                   expect=("make 1", "make 2", "arguments 3", "area 25", "tile", "attempt 0", "attempt 10", "attempt -10",
                           "attempt 99", "again 120", "make 3", "thread 418", "main 407", "drop 4", "drop 2", "drop 1"))

    # Rust.
    rust = ('{"five": 4, "one": 3, "three": 5}', "7.069 4.000 285", "10 [1, 1, 1, 1]", "use thread-local", "drop thread-local",
            "panicked: index out of bounds: the len is 0 but the index is 0", "drop while unwinding", "caught true", "Ok(7)",
            '["one", "two words"]', "Err(NotFound)")
    for name, options in [("plain", ""), ("optimized", "-O -Cpanic=unwind"), ("debug", "-g"), ("stripped", "-O -Cstrip=symbols"),
                          ("static", "-Ctarget-feature=+crt-static -Ccodegen-units=1")]:
        # Without a PDB there are no names in a backtrace.
        for system, linkers, named in ("gnu", EVERYONE, name != "stripped"), ("msvc", DRIVERS, None):
            yield Case(f"rust-{system}-{name}", [f"rustc --target=x86_64-pc-windows-{system} {options} S/hello.rs -o out.exe"],
                       ["rustc"], 17, ["out.exe", "one", "two words"], linkers=linkers,
                       expect=rust if named is None else (*rust, f"named {str(named).lower()}"))


def execute(command, where, env=None, timeout=60):
    try:
        return subprocess.run(command, cwd=where, env=env, capture_output=True, stdin=subprocess.DEVNULL, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise AssertionError(f"timed out after {timeout} s: {shlex.join(map(str, command))}") from None


# How the error of a program that did not end begins.
STUCK = "timed out after 60 s: wine"


def run_windows(command, where, env):
    """Run under Wine. QEMU, which emulates ARM64, crashes in about one of ten runs
    of a program with many threads, so then try again. This hides no wrong link that a
    run can show: Wine catches a program's own faults and exits with another status,
    and one that ruins even the stack pointer crashes QEMU every time."""
    for _ in range(4):
        result = execute(["wine", *command], where, env)
        if result.returncode >= 0 or b"qemu: uncaught target signal" not in result.stderr:
            break
    return result


def succeed(command, where, env=None, timeout=60):
    result = execute(command, where, env, timeout)
    if result.returncode:
        raise AssertionError(f"exited with {result.returncode}: {shlex.join(map(str, command))}\n"
                             + (result.stdout + result.stderr).decode(errors="replace")[-3000:])
    return result


def words(command):
    return [w.replace("S/", f"{SOURCES}/", 1) if w.startswith("S/") else w for w in shlex.split(command)]


def record(arguments):
    """Stand in for the linker that rustc calls. Its temporary files are kept
    for the linkers under test."""
    kept = Path("rustc-files").resolve()
    kept.mkdir()
    command = []
    for i, argument in enumerate(arguments):
        if argument.startswith("@"):
            sys.exit("rustc used a response file")
        if argument.endswith(".o") and Path(argument).is_file():
            argument = shutil.copyfile(argument, kept / f"{i}-{Path(argument).name}")
        command.append(str(argument))
    Path("rustc.json").write_text(json.dumps(command))
    Path("out.exe").touch()


def compile_rust(command, where):
    """Compile a program, up to the command that links it."""
    recorder = where / "recorder"
    recorder.write_text(f'#!/bin/sh\nexec {shlex.quote(sys.executable)} {shlex.quote(str(Path(__file__).resolve()))} --record "$@"\n')
    recorder.chmod(0o755)
    # The checkout pins the toolchain.
    sysroot = subprocess.run(["rustc", "--print=sysroot"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()
    # rustc would guess the kind of linker from its name.
    kind = "gcc" if "gnu" in command[1] else "msvc"
    succeed([Path(sysroot, "bin/rustc"), "--edition=2024", *command[1:], f"-Clinker={recorder}", f"-Clinker-flavor={kind}"], where)


def capture(driver, where, lld):
    """The link command a driver would run, as a list of words."""
    command = words(driver)
    if command == ["rustc"]:
        command = json.loads((where.parent / "rustc.json").read_text())
        if any(w.upper().startswith("/OUT:") for w in command):
            return ["lld-link", *command]
        command.insert(0, GCC)
    # Clang refuses -fuse-ld=lld unless it finds an LLD, which -B names.
    if "-fuse-ld=lld" in command:
        command.append(f"-B{lld}")
    log = succeed([*command, "-###"], where).stderr.decode()
    commands = [shlex.split(l) for l in log.splitlines() if l.startswith(" ")]
    if len(commands) != 1:
        raise AssertionError(f"expected one command from {driver}:\n{log}")
    return commands[0]


def program(linker, command, linkers):
    """The executable that stands in for the driver's linker."""
    if linker == "gnu":
        return shutil.which(GNU[command[command.index("-m") + 1]])
    # GCC calls GNU ld, through collect2. A drop-in linker should take after
    # the one the driver names.
    name = Path(command[0]).name
    return linkers[linker] / ("ld" if name == "collect2" and linker != "lld" else name.replace("collect2", "ld.lld"))


def runtime(command):
    """Where a program finds the DLLs of its compiler's own libraries."""
    paths = [Path(w[2:]).resolve() for w in command if w.startswith("-L/")]
    # LLVM-MinGW keeps them beside the directory of its libraries.
    paths += [p.parent / "bin" for p in paths if "aarch64" in str(p)]
    return ";".join("Z:" + str(p).replace("/", "\\") for p in paths if p.is_dir())


def vary(command, choice, arm64):
    """Random options to add to a link command."""
    groups = VARIED["lld-link" if Path(command[0]).name == "lld-link" else "ld"]
    chosen = [choice.choice(options) for chance, *options in groups if choice.random() < chance]
    # /lldmingw ignores LIB, where Microsoft's runtime is found. Windows starts no
    # ARM64 program that lacks /nxcompat.
    return [o for o in chosen if (o != "/lldmingw" or "-nodefaultlib" in command)
            and not (arm64 and o in ("--disable-nxcompat", "/nxcompat:no"))]


def examine(where):
    """Require the runtime checker to accept each file, if it is built."""
    if "LEAN_PATH" in os.environ:
        for image in sorted([*where.glob("*.exe"), *where.glob("*.dll")]):
            succeed([Path(os.environ["LEAN_PATH"], "PeLinkRuntimeReplay"), image], where)


def output(command):
    """The file that a link command writes."""
    for word, following in zip(command, [*command[1:], ""]):
        if word == "-o":
            return following
        if word.lower().startswith(("-out:", "/out:")):
            return word[5:]
    raise AssertionError(f"no output in {shlex.join(command)}")


def compare(case, linker, command, linked, where, env):
    """Require PeLinkMeaningReplay to find the inputs' meaning in the output, if it is built."""
    if "LEAN_PATH" not in os.environ or linker in REFUSED.get(case.name, ()):
        return
    result = succeed([Path(os.environ["LEAN_PATH"], "PeLinkMeaningReplay"), output(command), Path(linked).name,
                      *command[1:]], where, env, 300)
    # The claim passes over thread-local data that `_tls_used` leaves out. Real programs have none.
    if b" 0 left out of the template" not in result.stdout:
        raise AssertionError(f"{output(command)}: {result.stdout.decode()}")
    # Only LLD loses the rows of nameless COMDAT sections.
    if linker != "lld" and b" 0 lost exception rows" not in result.stdout:
        raise AssertionError(f"{output(command)}: {result.stdout.decode()}")


def check(case, root, linkers, wine, libraries):
    """Build once per linker, require what the case expects, and compare."""
    home = root / case.name
    home.mkdir()
    for command in case.compile:
        command = words(command)
        if command[0] == "rustc":
            compile_rust(command, home)
        else:
            succeed(command, home)
    seen, failures = {}, []
    for linker in case.linkers:
        where = home / linker
        where.mkdir()
        setting = {**os.environ, "BALD_CACHE": "0", "BALD_INCREMENTAL": str(int(linker == "incremental")),
                   "LIB": str(libraries)}
        # The same options for each linker.
        choice = random.Random(case.seed)
        try:
            commands = []
            for driver in case.link:
                command = capture(driver, where, linkers["lld"])
                added = [] if case.seed is None else vary(command, choice, case.arm64)
                command += added
                commands.append(command)
                (where / "links.json").write_text(json.dumps(commands, indent=1))
                # The Lean linker needs several seconds, and more if other tests run too.
                linked = program(linker, command, linkers)
                succeed([linked, *command[1:]], where, setting, 300)
                # The checker does not know all that each linker leaves out then.
                if "--export-all-symbols" not in added:
                    compare(case, linker, command, linked, where, setting)
            if case.seed is not None:
                examine(where)
            env = {**wine, "WINEPATH": runtime(commands[-1]), "PE_LINK_WORD": "a word"}
            result = run_windows(case.run, where, env)
            output = result.stdout.decode(errors="replace").replace("\r\n", "\n")
            lines = output.splitlines()
            missing = [l for l in case.expect if l not in lines]
            if result.returncode != case.status or missing:
                raise AssertionError(f"exited with {result.returncode}, not {case.status}; missing lines {missing}\n"
                                     f"{output[-3000:]}{result.stderr.decode(errors='replace')[-2000:]}")
            seen[linker] = output
        except AssertionError as error:
            failures.append(f"{linker}: {error}")
            if case.arm64 and STUCK in str(error):
                break  # The other linkers' programs would wait too, and main tries again.
    if len(set(seen.values())) > 1:
        failures.append(f"the outputs differ: {seen}")
    if failures:
        raise AssertionError("\n".join(failures))


def find_bald():
    """The checkout's Bald, which scripts/check-lean-formats.py has built."""
    if given := os.environ.get("BALD_DIR"):
        return Path(given, "ld.lld")
    subprocess.run(["cargo", "build", "--locked", "-p", "bald-pe", "--no-default-features"], cwd=ROOT, check=True)
    target = Path(os.environ.get("CARGO_TARGET_DIR") or "target")
    return ROOT / target / "debug/bald-pe"


def main():
    if sys.argv[1:2] == ["--record"]:
        return record(sys.argv[2:])
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bald", type=Path, help="a Bald executable (default: from BALD_DIR, or build bald-pe)")
    parser.add_argument("--lean", type=Path, help="also test this linker")
    parser.add_argument("--only", default="", help="run the cases whose names contain this text")
    parser.add_argument("--keep", type=Path, help="work in this new directory and leave the files there")
    parser.add_argument("--vary", type=int, metavar="COUNT", help="instead link this many times with random options")
    parser.add_argument("--seed", type=int, default=1, help="the first seed for --vary")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()

    work = [c for c in cases() if args.only in c.name]
    if not work:
        sys.exit("no matching case")
    if args.vary:
        # GNU ld lacks some of the options. Some change header fields that a program prints.
        work = [replace(case, name=f"{case.name}-{seed}", seed=seed, expect=(),
                        linkers=tuple(linker for linker in case.linkers if linker != "gnu"))
                for seed in range(args.seed, args.seed + args.vary) for case in [random.Random(-seed).choice(work)]]
    lean = args.lean
    if not lean and not args.vary and (built := os.environ.get("LEAN_PATH")):
        lean = Path(built, "PeLinkMain")
        if not lean.is_file():
            sys.exit(f"missing Lean linker: {lean}")
    if any(c.arm64 for c in work):
        # Last, so that its other commands do not hide Ubuntu's.
        os.environ["PATH"] += f"{os.pathsep}{arm64_windows.llvm_mingw()}"
    used = {words(c)[0] for case in work for c in case.compile + case.link}
    if missing := [t for t in sorted(used | {"wine", "wineserver"} | set(GNU.values())) if not shutil.which(t)]:
        sys.exit(f"missing tools: {', '.join(missing)}")

    with tempfile.TemporaryDirectory(prefix="pe-link-programs-") as temporary:
        root = args.keep.resolve() if args.keep else Path(temporary)
        root.mkdir(exist_ok=True)
        linkers = {"lld": Path(os.environ.get("LLD_DIR") or reference_lld_dir()), "gnu": None}
        bald = args.bald or find_bald()
        for name, path in *((b, bald) for b in BALD), ("lean", lean):
            if path:
                linkers[name] = Path(temporary) / f"tools-{name}"
                linkers[name].mkdir()
                for called in ("ld", "ld.lld", "lld-link"):
                    (linkers[name] / called).symlink_to(path.resolve())
        if lean:
            for case in work:
                case.linkers = ("lean", *case.linkers)

        libraries = Path(temporary) / "msvc"
        pe_msvc_libraries.build(libraries)
        failed = 0
        with ExitStack() as started, ThreadPoolExecutor(args.jobs) as pool:
            # A Wine for each machine that is needed.
            wines = {arm64: started.enter_context(arm64_windows.running(Path(temporary, f"wine-{arm64}"), arm64))
                     for arm64 in sorted({c.arm64 for c in work})}
            for env in wines.values():
                env["LC_ALL"] = "C.UTF-8"
            jobs = [(c.name, pool.submit(check, c, root, linkers, wines[c.arm64], libraries)) for c in work]
            errors = {name: error for name, job in jobs if (error := job.exception())}
            # QEMU can deadlock while a service of the ARM64 Wine starts, and then every program
            # there hangs. Try those in another Wine. One that hangs by itself does so again.
            stuck = [c for c in work if c.arm64 and STUCK in str(errors.get(c.name))]
            if stuck:
                print(f"trying {len(stuck)} ARM64 programs again that timed out", flush=True)
                again = started.enter_context(arm64_windows.running(Path(temporary, "wine-again"), True))
                again["LC_ALL"] = "C.UTF-8"
                (root / "again").mkdir()
                jobs = [(c.name, pool.submit(check, c, root / "again", linkers, again, libraries)) for c in stuck]
                errors |= {name: job.exception() for name, job in jobs}
            for name, error in errors.items():
                if error:
                    failed += 1
                    print(f"FAILED {name}: {error}", flush=True)
        if failed:
            sys.exit(f"{failed} of {len(work)} programs failed")
        print(f"{len(work)} Windows programs behaved the same with every linker{", Lean's too" if lean else ""}")


if __name__ == "__main__":
    main()
