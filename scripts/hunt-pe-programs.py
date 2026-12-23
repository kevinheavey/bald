#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Link large real Windows programs with LLD and Bald, and check the results.

    scripts/hunt-pe-programs.py WORK [NAME ...] [--bald EXE] [--no-run] [--keep]

Each program is linked with the pinned LLD, and with Bald's plain and its
incremental layout. For every link this

* runs the Lean checker of finished PE files on the result,
* compares what the checker decoded: headers, imports, exports, the unwind
  record of every function, thread-locals, load configuration and resources,
* runs the program under Wine and compares its output.

The programs, by name (a NAME selects those that contain it):

  capture-*   MSVC-style links of LLVM, Clang, Godot, Blender, O3DE, ripgrep
              and SQLite, recorded on Windows and published by artifacts.py.
              Microsoft's libraries are not published. verification/pe_link_real
              stands in for their static part and Wine's DLLs for the rest.
  llvm-*      All of LLVM and Clang from MSYS2's static libraries, for ARM64
              and i386, as programs and as DLLs of over 200 MB.
  c-*, cxx-*  SQLite, Lua, Zstandard and Catch2's own tests, from source.
  rust-*      ripgrep for the MinGW targets, from source.

WORK keeps downloads and builds between runs, 23 GB for everything.
Linked files are deleted once checked, except with --keep. It needs the packages
of scripts/setup.sh, Wine, the Rust targets that `rust-*` names and, for the
checker, Lean. See clanker-docs/pe-real-programs.md.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import time
import urllib.parse

from reference_lld import reference_lld_dir

ROOT = Path(__file__).resolve().parent.parent
VERIFICATION = ROOT / "verification"
SOURCES = VERIFICATION / "pe_link_real"
WINE = Path("/usr/lib/x86_64-linux-gnu/wine/x86_64-windows")
LINKERS = ("lld", "bald", "incremental")
ARTIFACTS = "https://github.com/kevinheavey/bald-artifacts/releases/download/captures-windows-x64/"
MSYS2 = "https://repo.msys2.org/mingw/"
LLVM_MINGW = ("https://github.com/mstorsjo/llvm-mingw/releases/download/20251216/"
              "llvm-mingw-20251216-ucrt-ubuntu-22.04-x86_64.tar.xz",
              "db561734a05eb4a0695d5e901aadd6c1cda74bba4c9e102b677f81c6fd59849a")
SQLITE = ("https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip",
          "1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032")
LUA = ("https://www.lua.org/ftp/lua-5.4.7.tar.gz", "9fbf5e28ef86c69858f6d3d34eccc32e911c1a28b4120ff3e84aaa70cfbf1e30")
ZSTD = ("https://github.com/facebook/zstd/releases/download/v1.5.7/zstd-1.5.7.tar.gz",
        "eb33e51f49a15e023950cd7825ca74a4a2b43db8354825ac24fc1b7ee09e6fa3")
CATCH = ("https://github.com/catchorg/Catch2/archive/refs/tags/v3.11.0.tar.gz",
         "82fa1cb59dc28bab220935923f7469b997b259eb192fb9355db62da03c2a3137")
RIPGREP = ("https://static.crates.io/crates/ripgrep/ripgrep-14.1.1.crate",
           "f77b8032dc584527975f34aa5a897d0ef5a785573fda778771a614ff9da501d9")
CPUS = os.cpu_count() or 1


@dataclass
class Link:
    """One output. `command` lacks the linker and its output options."""
    name: str
    flavor: str  # ld.lld or lld-link
    command: list
    where: Path
    suffix: str = "exe"
    # Arguments of each run, after the program. `{tmp}` is an empty directory.
    runs: list = field(default_factory=list)
    stdin: bytes = b""
    path: list = field(default_factory=list)  # directories with DLLs
    lld_fault: str | None = None  # why the checker is right to refuse LLD's file


def run(command, where=None, env=None, **options):
    result = subprocess.run(list(map(str, command)), cwd=where, env=env, capture_output=True, **options)
    if result.returncode:
        text = (result.stdout + result.stderr).decode(errors="replace")[-3000:]
        raise RuntimeError(f"{' '.join(map(str, command))[:500]}\nexited with {result.returncode}\n{text}")
    return result.stdout.decode(errors="replace")


def download(url, digest, path):
    """Fetch a file once. Its digest is checked if it is known."""
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        part = path.with_name(path.name + ".part")
        run(["curl", "-sSfL", "--retry", "3", "-o", part, url])
        with part.open("rb") as file:
            found = hashlib.file_digest(file, "sha256").hexdigest()
        if digest and found != digest:
            part.unlink()
            raise RuntimeError(f"{url} has SHA-256 {found}, not {digest}")
        part.rename(path)
    return path


def unpack(archive, into):
    """Unpack once, then delete the archive, which can be large."""
    into.mkdir(parents=True, exist_ok=True)
    if archive.suffix == ".zip":
        run(["unzip", "-qo", archive, "-d", into])
    else:
        compression = "--zstd" if archive.suffix == ".zst" else "--auto-compress"
        run(["tar", compression, "-xf", archive, "-C", into, "--exclude=*/share/*"])
    archive.unlink()


def once(marker, build):
    """Run `build` unless an earlier run finished it."""
    if not marker.exists():
        build()
        marker.parent.mkdir(parents=True, exist_ok=True)
        marker.touch()


def source(work, pin):
    name = pin[0].split("/")[-1]
    into = work / "sources" / re.sub(r"\.(tar\.\w+|zip|crate)$", "", name)
    once(into / ".complete", lambda: unpack(download(*pin, work / "downloads" / name.replace(".crate", ".tar.gz")), into))
    return next(p for p in into.iterdir() if p.is_dir())


# Links captured on Windows.

def exports():
    """Which of Wine's DLLs has each name, preferring the newest C runtime."""
    first = ["ucrtbase", "vcruntime140", "vcruntime140_1", "msvcp140", "msvcp140_1", "msvcp140_2",
             "msvcp140_atomic_wait", "concrt140", "kernel32", "user32", "advapi32", "gdi32", "ole32", "oleaut32",
             "shell32", "ws2_32", "ntdll"]
    old = re.compile(r"msv|ucrt|vcrun|concrt|api-|ext-")
    names = first + sorted(p.stem for p in WINE.glob("*.dll") if p.stem not in first and not old.match(p.stem))
    with ThreadPoolExecutor(CPUS) as pool:
        # A few of Wine's DLLs export nothing, which the tool calls an error.
        dumps = pool.map(lambda n: subprocess.run(["llvm-readobj", "--coff-exports", WINE / f"{n}.dll"], text=True,
                                                  capture_output=True).stdout, names)
        found = {}
        for name, dump in zip(names, dumps):
            for export in re.findall(r"^  Name: (\S+)$", dump, re.M):
                found.setdefault(export, f"{name}.dll")
    return found


def stand_in(work, name, arguments, where, lld):
    """Arguments that replace Microsoft's libraries for one link."""
    crt = work / "crt"
    clang = ["clang++", "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-fno-builtin", "-fno-exceptions",
             "-Xclang", "-fno-threadsafe-statics", "-w", "-c"]
    crt.mkdir(exist_ok=True)
    entries = ("console", "wide", "window")
    for part in ("crt", *entries):
        run([*clang, SOURCES / f"{part}.cc", "-o", crt / f"{part}.obj"])
    for part in entries:
        (crt / f"{part}.lib").unlink(missing_ok=True)
        run(["llvm-ar", "rcs", crt / f"{part}.lib", crt / f"{part}.obj"])
    base = [crt / "crt.obj", *(crt / f"{p}.lib" for p in entries), "/nodefaultlib", "/ignore:4217,4049,4286,4099,importeddllmain"]

    # Let LLD say what is missing, before it collects unused code.
    into = work / "links" / name / "libraries"
    shutil.rmtree(into, ignore_errors=True)
    into.mkdir(parents=True)
    response = into / "probe.rsp"
    options = [a for a in arguments if not a.lower().startswith(("/debug", "/opt:"))]
    write_response(response, [*options, *base, "/force:unresolved", "/demangle:no", "/opt:noref", "/errorlimit:0",
                              f"/out:{into / 'probe.exe'}"])
    probe = subprocess.run([lld / "lld-link", f"@{response}"], cwd=where, capture_output=True, text=True, errors="replace")
    (into / "probe.exe").unlink(missing_ok=True)
    missing = sorted(set(re.findall(r"undefined symbol: (.*)", probe.stdout + probe.stderr)))
    known = exports()
    libraries, trapped = {}, []
    for symbol in missing:
        plain = symbol.removeprefix("__imp_")
        if plain in known:
            libraries.setdefault(known[plain], set()).add(plain)
        else:
            trapped.append(symbol)
    # For delay.cc.
    libraries.setdefault("kernel32.dll", set()).update(("LoadLibraryA", "GetProcAddress"))
    for library, names in libraries.items():
        (into / f"{library}.def").write_text(f"LIBRARY {library}\nEXPORTS\n" + "".join(f'"{n}"\n' for n in sorted(names)))
        run(["llvm-dlltool", "-m", "i386:x86-64", "-d", into / f"{library}.def", "-l", into / f"{library}.lib"])
    # Whatever is left stops the program if it is ever used.
    text = [".text", "gone: ud2", ".p2align 4"]
    for symbol in trapped:
        slot = symbol.startswith("__imp_")
        text += [".data" if slot else ".text", ".p2align 4", f'.globl "{symbol}"', f'"{symbol}":',
                 ".quad gone" if slot else "ud2", ".zero 14"]
    (into / "trap.s").write_text("\n".join(text) + "\n")
    run(["clang", "--target=x86_64-pc-windows-msvc", "-c", into / "trap.s", "-o", into / "trap.obj"])
    print(f"{name}: {len(missing)} names from Microsoft's libraries, of which {len(trapped)} stop the program", flush=True)
    return [*base, into / "trap.obj", *(into / f"{n}.lib" for n in libraries)]


def capture(work, name, lld):
    index = json.loads((ROOT / "scripts/artifacts.json").read_text())["captures-windows-x64"][name]
    root = work / "captures" / name
    manifest = json.loads(download(ARTIFACTS + index["manifest"], index["sha256"], work / "captures" / f"{name}.json").read_text())

    def fetch():
        def part(p):
            unpack(download(ARTIFACTS + p["asset"], p["sha256"], work / "downloads" / p["asset"]), root)
        with ThreadPoolExecutor(3) as pool:
            list(pool.map(part, manifest["parts"]))
        for copy in manifest.get("copies", []):
            (root / copy["path"]).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / copy["from"], root / copy["path"])

    once(root / ".complete", fetch)
    arguments = []
    own = ("/out:", "/pdb", "/implib:", "/natvis:", "/manifest", "/map", "/lldmap", "/nologo", "/wx")
    for argument in json.loads((root / manifest["capture"]).read_text())["arguments"]:
        if argument.lower().startswith(own):
            continue
        if found := re.match(r"(/\w+:)?D:\\bald-workloads\\(.*)", argument.strip('"'), re.I):
            path = found[2].replace("\\", "/")
            # Absent files are the vendor's.
            if (root / path).exists():
                arguments.append((found[1] or "") + path)
        elif argument.startswith("/") and not argument.lower().startswith("/defaultlib:"):
            arguments.append(argument)
    return [*arguments, *stand_in(work, f"capture-{name}", arguments, root, lld)], root


def captures(work, wanted, lld):
    query = b"""create table t(a, b); insert into t values (1, 'x'), (2, 'y');
select sum(a), group_concat(b) from t; select sqlite_version();
with recursive c(n) as (select 1 union all select n + 1 from c where n < 100000) select sum(n), avg(n) from c;
create virtual table f using fts5(x); insert into f values ('the quick brown fox'); select * from f('quick');
select json_extract('{"a":[1,2]}', '$.a[1]'), printf('%.3f', 2.0 / 3), hex(zeroblob(4)); select * from nothing;
"""
    here = "Z:" + str(SOURCES).replace("/", "\\")
    flags = ["-c", "-O2", "--target=x86_64-pc-windows-msvc", "-ffreestanding", "-fno-exceptions", "-w",
             "-mno-incremental-linker-compatible"]  # No timestamps.
    ruled = {
        "sqlite": ([[":memory:"]], query),
        "ripgrep": ([["--version"], ["--sort", "path", "-n", "-i", r"operator (new|delete)\b", here],
                     ["--sort", "path", "-U", "-o", r"IMPORT int [a-z_]+\(.*\n.*;", here]], b""),
        "lld": ([["-flavor", "link", "--version"], ["-flavor", "gnu", "--help"], ["-flavor", "wasm", "nothing.o"]], b""),
        "clang": ([["--version"], [*flags, here + r"\crt.cc", "-o", r"{tmp}\crt.obj"],
                   [*flags, "-S", "-emit-llvm", here + r"\crt.cc", "-o", "-"], ["-fsyntax-only", here + r"\none.cc"]], b""),
        "godot": ([["--headless", "--version"], ["--headless", "--help"]], b""),
        "blender": ([], b""),
        "o3de": ([], b""),
    }
    for name, (runs, stdin) in ruled.items():
        # The same program under options that change whole tables.
        variants = {"": [], "-whole": ["/opt:noref,noicf"], "-fixed": ["/fixed", "/dynamicbase:no"], "-guarded": ["/guard:cf"],
                    "-delayed": ["/delayload:advapi32.dll", "/delayload:shell32.dll", "/delayload:ole32.dll"],
                    "-merged": ["/merge:.rdata=.text", "/merge:.pdata=.text"]}
        variants = {f"capture-{name}{v}": o for v, o in variants.items() if not v or name in ("ripgrep", "lld")}
        if not any(map(wanted, variants)):
            continue
        arguments, root = capture(work, name, lld)
        for title, options in variants.items():
            if wanted(title):
                extra = [delay_helper(work)] if title.endswith("-delayed") else []
                yield Link(title, "lld-link", [*arguments, *options, *extra], root, runs=runs, stdin=stdin,
                           lld_fault="exception directory overlap" if name == "blender" else None)


def delay_helper(work):
    path = work / "crt/delay.obj"
    run(["clang++", "--target=x86_64-pc-windows-msvc", "-O1", "-ffreestanding", "-fno-builtin", "-w", "-c",
         SOURCES / "delay.cc", "-o", path])
    return path


# LLVM and Clang from MSYS2.

def package(work, repository, prefix, name, into):
    """The newest version of an MSYS2 package, or of the version that `name` starts."""
    page = work / "msys2" / f"{repository}.html"
    if not page.exists():
        download(f"{MSYS2}{repository}/", None, page)
    files = [urllib.parse.unquote(f) for f in re.findall(r'href="(mingw-w64-[^"]*\.zst)"', page.read_text())]
    pattern = re.compile(rf"mingw-w64-{re.escape(prefix)}-{re.escape(name)}" + ("" if name[-1] == "." else "-") + r"\d[^-]*-\d+-any\.")
    newest = max((f for f in files if pattern.match(f)),
                 key=lambda f: [int(x) if x.isdigit() else -1 for x in re.split(r"(\d+)", f)][1::2])
    unpack(download(f"{MSYS2}{repository}/{urllib.parse.quote(newest)}", None, work / "downloads" / newest), into)


def llvm_mingw(work):
    into = work / "llvm-mingw"
    once(into / ".complete", lambda: unpack(download(*LLVM_MINGW, work / "downloads/llvm-mingw.tar.xz"), into))
    return next(p for p in into.iterdir() if p.is_dir()) / "bin"


def llvm(work, wanted):
    common = ["llvm", "llvm-libs", "clang", "zlib", "zstd", "libxml2", "libffi", "libiconv", "xz", "winpthreads", "crt"]
    for machine, repository, prefix, own, target, emulation, underscore in [
            ("arm64", "clangarm64", "clang-aarch64", ["libc++", "libunwind", "compiler-rt"], "aarch64", "arm64pe", ""),
            # Its LLVM needs the thread-locals of an older libstdc++.
            ("i386", "mingw32", "i686", ["gcc-15."], "i686", "i386pe", "_")]:
        names = [f"llvm-{machine}{kind}" for kind in ("", "-collected", "-library")]
        if not any(map(wanted, names)):
            continue
        into = work / "msys2" / repository

        def fetch():
            for name in common + own:
                package(work, repository, prefix, name, into)
        once(into / ".complete", fetch)
        lib = into / repository / "lib"
        user = into / "user.o"
        run([llvm_mingw(work) / f"{target}-w64-mingw32-clang", "-O1", "-c", "-I", lib.parent / "include",
             SOURCES / "llvm_user.c", "-o", user])
        archives = sorted(p for p in [*lib.glob("libLLVM*.a"), *lib.glob("libclang*.a")]
                          if not p.name.endswith(".dll.a") and "gtest" not in p.name.lower())
        backend = [a for a in archives if a.name.startswith("libLLVM")]
        start, end = [], []
        if machine == "arm64":
            runtime = ["-lc++", "-lc++abi", "-lunwind", next(lib.glob("clang/*/lib/windows/libclang_rt.builtins-*.a")), "-lucrt"]
        else:
            gcc = next(p for p in lib.glob("gcc/*/*") if p.is_dir())
            start, end = [gcc / "crtbegin.o"], [gcc / "crtend.o"]
            runtime = [f"-L{gcc}", "-lstdc++", "-lgcc_eh", "-lgcc", "-lmsvcrt"]
        system = ["-lwinhttp", "-lcrypt32", "-l:libxml2.dll.a", "-lz", "-lzstd", "-lffi", "-llzma", "-liconv", "-lpsapi",
                  "-lshell32", "-lole32", "-luuid", "-ladvapi32", "-lws2_32", "-lntdll", "-lversion", "-lbcrypt"]
        # Everything but the C runtime's own start object comes after it.
        tail = ["--start-group", *system, *runtime, "-lmingw32", "-lmoldname", "-lmingwex", "-lpthread", "-lkernel32",
                "-luser32", "--end-group", *end]
        head = ["-m", emulation, "--dynamicbase", f"-L{lib}", "-Bstatic"]
        program = ["-e", f"{underscore}mainCRTStartup", lib / "crt2.o", *start, user, "--start-group", *backend, "--end-group", *tail]
        runs = [[]] if machine == "i386" else []
        dlls = [lib.parent / "bin"]
        # The i386 archives have stale address tables, which LLD and Bald refuse with ICF.
        fold = ["--icf=all"] if machine == "arm64" else []
        entry = "_DllMainCRTStartup@12" if underscore else "DllMainCRTStartup"
        for name, link in zip(names, [
                Link(names[0], "ld.lld", [*head, *program], into, runs=runs, path=dlls),
                Link(names[1], "ld.lld", [*head, "--gc-sections", "-s", *fold, *program], into, runs=runs, path=dlls),
                Link(names[2], "ld.lld", [*head, "--shared", "--exclude-all-symbols", "-e", entry, lib / "dllcrt2.o", *start,
                                          "--whole-archive", *archives, "--no-whole-archive", *tail], into, "dll")]):
            if wanted(name):
                yield link


# Programs built from source.

def driver_link(command, where):
    """The linker arguments that a compiler driver would pass, without the output."""
    log = subprocess.run([*map(str, command), "-###"], cwd=where, capture_output=True, text=True, check=True).stderr
    line = [shlex.split(l) for l in log.splitlines() if l.startswith(" ") and ("ld" in l or "collect2" in l)][-1]
    words, skip = [], False
    for word in line[1:]:
        if skip or word in ("-o", "--out-implib") or word.startswith("-plugin"):
            skip = not skip and word in ("-o", "--out-implib", "-plugin")
            continue
        words.append(word)
    return words


def toolchains(work):
    """C and C++ compilers by name, with their machine and where their DLLs are."""
    clang = llvm_mingw(work)
    for name, target in ("clang", "x86_64"), ("clang-i386", "i686"), ("clang-arm64", "aarch64"):
        yield name, clang / f"{target}-w64-mingw32-clang", clang / f"{target}-w64-mingw32-clang++", clang.parent / f"{target}-w64-mingw32/bin"
    # GCC's own DLLs are beside its libraries.
    for name, prefix in ("gcc", "x86_64-w64-mingw32"), ("gcc-i386", "i686-w64-mingw32"):
        yield name, f"{prefix}-gcc", f"{prefix}-g++", next(iter(sorted(Path(f"/usr/lib/gcc/{prefix}").glob("*-win32"))), Path("/nowhere"))


def compile_all(compiler, sources, flags, into):
    into.mkdir(parents=True, exist_ok=True)
    objects = [into / (re.sub(r"\W", "_", str(s)[-60:]) + ".o") for s in sources]

    def one(pair):
        if not pair[1].exists():
            run([compiler, *flags, "-c", pair[0], "-o", pair[1]])
    with ThreadPoolExecutor(CPUS) as pool:
        list(pool.map(one, zip(sources, objects)))
    return objects


def programs(work, wanted):
    script = b"local t = {} for i = 1, 1000 do t[i] = (i * 7919) % 1009 end table.sort(t) print(t[1], t[500], #t)\n" \
             b"print(pcall(error, 'raised')) print(string.format('%5.2f %q', 3.14159, 'a\\nb'), 7 // 2, 2 ^ 0.5)\n" \
             b"print(select('#', table.unpack(t)), coroutine.wrap(function() coroutine.yield(42) end)())\n"
    query = b"create table t(a, b); insert into t values (1, 'x'), (2, 'y'); select sum(a), group_concat(b) from t;\n" \
            b"select printf('%.3f', 2.0 / 3), typeof(9223372036854775807 + 1); select * from nothing;\n"
    for name, cc, cxx, dlls in toolchains(work):
        x86 = "arm64" not in name
        kinds = {"c-sqlite": "sqlite", "c-lua": "lua", "c-zstd": "zstd", "cxx-catch": "catch"}
        for kind in kinds:
            title = f"{kind}-{name}"
            if not wanted(title):
                continue
            into = work / "objects" / title
            if kind == "c-sqlite":
                src = source(work, SQLITE)
                objects = compile_all(cc, [src / "sqlite3.c", src / "shell.c"], ["-O2", "-g"], into)
                yield Link(title, "ld.lld", driver_link([cc, *objects, "-o", "x.exe"], into), into,
                           runs=[[":memory:"]] if x86 else [], stdin=query, path=[dlls])
                yield Link(f"{title}-library", "ld.lld", driver_link([cc, "-shared", objects[0], "-o", "x.dll"], into), into, "dll")
            elif kind == "c-lua":
                src = source(work, LUA) / "src"
                objects = compile_all(cc, [p for p in sorted(src.glob("*.c")) if p.name != "luac.c"], ["-O2", "-ffunction-sections"], into)
                yield Link(title, "ld.lld", driver_link([cc, *objects, "-Wl,--gc-sections", "-o", "x.exe"], into), into,
                           runs=[["-"]] if x86 else [], stdin=script, path=[dlls])
            elif kind == "c-zstd":
                src = source(work, ZSTD)
                parts = [p for d in ("common", "compress", "decompress", "dictBuilder") for p in sorted((src / "lib" / d).glob("*.c"))]
                parts += sorted((src / "programs").glob("*.c"))
                objects = compile_all(cc, parts, ["-O2", "-DZSTD_DISABLE_ASM", "-DZSTD_MULTITHREAD"], into)
                yield Link(title, "ld.lld", driver_link([cc, *objects, "-s", "-o", "x.exe"], into), into,
                           runs=[["-19", "-c"]] if x86 else [], stdin=script * 500, path=[dlls])
            else:
                src = source(work, CATCH)
                # Clang 21 refuses one file.
                tests = [p for p in sorted((src / "tests/SelfTest").rglob("*.cpp")) if p.name != "Misc.tests.cpp"]
                parts = [*sorted((src / "src").rglob("*.cpp")), *tests]
                config = into / "include/catch2"
                config.mkdir(parents=True, exist_ok=True)
                (config / "catch_user_config.hpp").write_text(
                    "#define CATCH_CONFIG_DEFAULT_REPORTER \"console\"\n#define CATCH_CONFIG_CONSOLE_WIDTH 80\n")
                flags = ["-std=c++17", "-O1", "-w", "-Wa,-mbig-obj", "-I", src / "src", "-I", config.parent, "-I", src / "tests/SelfTest"]
                objects = compile_all(cxx, parts, flags, into)
                # libstdc++'s header names this without i386's underscore. Nothing uses it.
                if name == "gcc-i386":
                    (into / "names.s").write_text(".globl _ZSt21ios_base_library_initv\n_ZSt21ios_base_library_initv = 0\n")
                    objects += compile_all(cxx, [into / "names.s"], [], into)
                yield Link(title, "ld.lld", driver_link([cxx, *objects, "-o", "x.exe"], into), into,
                           runs=[["--rng-seed", "1", "~[approvals]~[!benchmark]~[benchmark]"]] if x86 else [], path=[dlls])


def rust(work, wanted):
    clang = llvm_mingw(work)
    for target, prefix in [("x86_64-pc-windows-gnu", None), ("i686-pc-windows-gnu", None),
                           ("x86_64-pc-windows-gnullvm", "x86_64"), ("aarch64-pc-windows-gnullvm", "aarch64")]:
        title = f"rust-{target}"
        if not wanted(title):
            continue
        into = work / "objects" / title
        driver = clang / f"{prefix}-w64-mingw32-clang" if prefix else f"{target.split('-')[0]}-w64-mingw32-gcc"

        def build():
            # Keep what rustc gives its linker, some of which it deletes.
            into.mkdir(parents=True, exist_ok=True)
            wrapper = into / "linker"
            wrapper.write_text(f"""#!/bin/sh
case "$*" in *build_script*) ;; *) d=$(dirname "$0")/inputs; mkdir -p "$d"
n=0; : > "$d/arguments"; for a in "$@"; do
if [ -f "$a" ]; then n=$((n+1)); cp "$a" "$d/$n-$(basename "$a")"; a="$d/$n-$(basename "$a")"; fi
printf '%s\\n' "$a" >> "$d/arguments"; done ;; esac
exec {driver} "$@"
""")
            wrapper.chmod(0o755)
            env = {**os.environ, "CARGO_TARGET_DIR": str(into / "target"), "RUSTFLAGS": f"-C linker={wrapper}"}
            env.pop("CARGO_BUILD_TARGET", None)
            run(["cargo", "build", "--release", "--locked", "--target", target], source(work, RIPGREP), env)
        once(into / ".complete", build)
        words = (into / "inputs/arguments").read_text().splitlines()
        # Libraries that rustc names by directory stay where they are.
        command = driver_link([driver, *words], source(work, RIPGREP))
        here = "Z:" + str(SOURCES).replace("/", "\\")
        runs = [] if prefix == "aarch64" else [["--version"], ["--sort", "path", "-n", r"operator (new|delete)\b", here]]
        dlls = [clang.parent / f"{prefix}-w64-mingw32/bin"] if prefix else []
        yield Link(title, "ld.lld", command, source(work, RIPGREP), runs=runs, path=dlls)


# Linking and checking.

def write_response(path, arguments):
    path.write_text("".join('"' + str(a).replace("\\", "\\\\" if path.suffix == ".gnu" else "\\") + '"\n' for a in arguments))


def link_with(link, linker, tools, into):
    output = into / f"{linker}.{link.suffix}"
    output.unlink(missing_ok=True)
    env = {**os.environ, "BALD_CACHE": "0", "BALD_INCREMENTAL": str(int(linker == "incremental"))}
    if link.flavor == "lld-link":
        response = into / f"{linker}.rsp"
        write_response(response, [*link.command, f"/out:{output}", f"/pdb:{into / linker}.pdb", f"/implib:{into / linker}.lib"])
    else:
        response = into / f"{linker}.gnu"
        write_response(response, [*link.command, "-o", output])
    start = time.monotonic()
    result = subprocess.run([tools[linker] / link.flavor, f"@{response}"], cwd=link.where, env=env, capture_output=True, text=True,
                            errors="replace")
    (into / f"{linker}.pdb").unlink(missing_ok=True)
    (into / f"{linker}.log").write_text(result.stdout + result.stderr)
    if result.returncode or not output.exists():
        raise AssertionError(f"{linker} exited with {result.returncode}: {(result.stdout + result.stderr)[:1500]}")
    return output, time.monotonic() - start


def decode(path, lean):
    """What the checker found, without what may differ between two layouts."""
    checks = [subprocess.Popen([lean / f"PeLink{kind}Replay", path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
              for kind in ("Image", "Runtime")]
    (image, _), (runtime, refused) = [c.communicate() for c in checks]
    if checks[1].returncode:
        raise AssertionError(f"the checker refused {path.name}: {refused.strip().removeprefix(f'{path}: ')}")
    view = json.loads(image)
    if "error" in view:
        raise AssertionError(f"the checker refused {path.name}: {view['error']}")
    facts = {k: view[k] for k in ("machine", "library", "base", "subsystem", "characteristics", "protections", "sectionAlign",
                                  "fileAlign", "stack", "heap")}
    facts["imports"] = summary_of_imports(view)
    facts["exports"] = summary_of_exports(view)
    functions, current = Counter(), []
    for line in runtime.splitlines():
        word, *values = line.split(" ")
        if word == "function":
            functions[tuple(current)] += bool(current)
            current = [int(values[1]) - int(values[0])]
        elif word in ("record", "step", "packed", "epilogue"):
            current.append(line)
        elif word in ("chain", "handler"):
            current.append(word)
        elif word == "tls":
            facts["tls"] = [int(values[1]) - int(values[0]), *values[3:]]
        elif word == "config":
            facts["config"] = [values[0], values[1], values[3]]
        elif word == "resource":
            facts.setdefault("resources", []).append([*values[:3], *values[4:]])
        else:
            facts[word] = len(values)
    functions[tuple(current)] += bool(current)
    facts["functions"] = +functions
    return facts, sum(functions.values())


def summary_of_imports(view):
    return sorted([library.lower(), delayed, sorted(str(name) for _, name in slots)] for library, delayed, slots in view["imports"])


def summary_of_exports(view):
    # The address of an export depends on the layout, but not a forwarder.
    return [[ordinal, names, target if isinstance(target, str) else ""] for ordinal, names, target in view["exports"]]


def difference(one, two):
    """The first facts that two images disagree about."""
    out = []
    for key in one.keys() | two.keys():
        a, b = one.get(key), two.get(key)
        if a != b:
            if isinstance(a, Counter):
                a, b = list((a - b).items())[:3], list((b - a).items())[:3]
            elif isinstance(a, list) and isinstance(b, list):
                a, b = [x for x in a if x not in b][:3], [x for x in b if x not in a][:3]
            out.append(f"{key}: {str(a)[:600]} against {str(b)[:600]}")
    return "\n".join(out)


def execute(link, path, wine, into):
    seen = []
    env = {**wine, "WINEPATH": ";".join("Z:" + str(p).replace("/", "\\") for p in link.path)}
    # Programs print their own names.
    shared = into / f"program.{link.suffix}"
    shutil.copyfile(path, shared)
    for arguments in link.runs:
        scratch = into / "scratch"
        shutil.rmtree(scratch, ignore_errors=True)
        scratch.mkdir()
        words = [a.replace("{tmp}", "Z:" + str(scratch).replace("/", "\\")) for a in arguments]
        result = subprocess.run(["wine", shared, *words], cwd=scratch, env=env, input=link.stdin, capture_output=True, timeout=600)
        made = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(scratch.iterdir())}
        seen.append((result.returncode, result.stdout, result.stderr, made))
    shared.unlink()
    return seen


def check(link, tools, lean, wine, work, options):
    into = work / "links" / link.name
    into.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    problems, reference, notes = [], None, []
    for linker in LINKERS:
        try:
            path, seconds = link_with(link, linker, tools, into)
            facts, functions = decode(path, lean)
            ran = execute(link, path, wine, into) if link.runs and not options.no_run else []
            notes.append(f"{linker} {path.stat().st_size / 1e6:.0f} MB in {seconds:.1f} s")
            for arguments, (status, stdout, stderr, made) in zip(link.runs, ran):
                (into / f"{linker}.out").write_bytes(stdout + stderr)
                if status > 200 or not stdout + stderr + b"".join(k.encode() for k in made):
                    problems.append(f"{linker}: {arguments[:3]} exited with {status}: {(stdout + stderr)[-500:]}")
            if reference is None:
                reference, first = (facts, ran), linker
                notes.append(f"{functions} functions, {len(ran)} runs")
            else:
                if found := difference(reference[0], facts):
                    problems.append(f"{first} and {linker} differ in {found}")
                if reference[1] != ran:
                    problems.append(f"{first} and {linker} behave differently: {str(reference[1])[:900]} against {str(ran)[:900]}")
        except (AssertionError, subprocess.TimeoutExpired) as error:
            if linker == "lld" and link.lld_fault and link.lld_fault in str(error):
                notes.append("lld wrong as expected")
            else:
                problems.append(str(error))
    if not options.keep:
        for path in into.glob("*.*"):
            if path.suffix in (".exe", ".dll", ".lib"):
                path.unlink()
    print(f"{'FAILED' if problems else 'ok'} {link.name}: {', '.join(notes)}, {time.monotonic() - start:.0f} s in all", flush=True)
    for problem in problems:
        print("  " + problem.replace("\n", "\n    "), flush=True)
    return not problems


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("work", type=Path)
    parser.add_argument("names", nargs="*", help="only programs whose names contain one of these")
    parser.add_argument("--bald", type=Path, help="a Bald executable (default: build bald-pe with optimizations)")
    parser.add_argument("--no-run", action="store_true", help="link and check only")
    parser.add_argument("--keep", action="store_true", help="keep the linked files, in WORK/links")
    parser.add_argument("--jobs", type=int, default=max(1, CPUS // 2), help="programs to check at once")
    options = parser.parse_args()
    work = options.work.resolve()
    work.mkdir(parents=True, exist_ok=True)

    bald = options.bald
    if not bald:
        run(["cargo", "build", "--release", "--locked", "-p", "bald-pe", "--no-default-features"], ROOT)
        bald = ROOT / os.environ.get("CARGO_TARGET_DIR", "target") / "release/bald-pe"
    tools = {"lld": Path(reference_lld_dir()), "bald": work / "bald", "incremental": work / "bald"}
    shutil.rmtree(tools["bald"], ignore_errors=True)
    tools["bald"].mkdir()
    for name in ("ld.lld", "lld-link"):
        (tools["bald"] / name).symlink_to(bald.resolve())

    sources = sorted([*VERIFICATION.glob("PeLink*.lean"), *VERIFICATION.glob("CoreLink*.lean"), ROOT / "lean-toolchain"])
    key = hashlib.sha256(b"".join(p.read_bytes() for p in sources)).hexdigest()[:16]
    lean = work / f"checker-{key}"

    def build():
        lean.mkdir(exist_ok=True)
        run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", "--opt", "2", "--exe", "PeLinkImageReplay",
             "--exe=PeLinkRuntimeReplay", "PeLinkImageRuntime"], VERIFICATION, {**os.environ, "LEAN_PATH": str(lean)})
    once(lean / ".complete", build)

    wine = {**os.environ, "WINEPREFIX": str(work / "wine"), "WINEDEBUG": "-all", "LC_ALL": "C.UTF-8",
            "WINEDLLOVERRIDES": "mscoree,mshtml,winemenubuilder.exe="}
    wine.pop("DISPLAY", None)
    if not options.no_run:
        subprocess.run(["wineboot", "-i"], env=wine, check=True, timeout=300, capture_output=True)

    seen = []

    def wanted(name):
        return not options.names or any(n in name for n in options.names)

    def links():
        yield from captures(work, wanted, tools["lld"])
        yield from llvm(work, wanted)
        yield from programs(work, wanted)
        yield from rust(work, wanted)

    try:
        with ThreadPoolExecutor(options.jobs) as pool:
            waiting = []
            for link in links():
                waiting.append(pool.submit(check, link, tools, lean, wine, work, options))
            seen = [w.result() for w in waiting]
    finally:
        subprocess.run(["wineserver", "-k"], env=wine)
    if not seen:
        sys.exit("no matching program")
    if not all(seen):
        sys.exit(f"{seen.count(False)} of {len(seen)} programs failed")
    print(f"{len(seen)} programs passed")


if __name__ == "__main__":
    main()
