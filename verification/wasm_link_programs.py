#!/usr/bin/env python3
"""Link a corpus of WebAssembly programs and run them in Node.

Clang and rustc call each linker themselves, as `wasm-ld`. Every linker's
program must print the recorded output, and import and export the same names
as LLD's. The sources are in `wasm_link_programs/`. Each linked module must also be
right for its command, as the claim about whole links says (`WasmLinkClaimMain`).

The Lean linker links every case. It is the
`WasmLinkMain` that scripts/check-lean-formats.py compiles. Set `LEAN_PATH` to
its directory to use it otherwise.

`--linker NAME=PATH` tests another linker. `--keep DIRECTORY` leaves the files
of case C from linker L in `DIRECTORY/C/L`. Its `link-N` directories hold each
command that a driver ran, in `command.json`, with copies of its inputs and
output. The command runs again from inside that directory.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from reference_lld import reference_lld_dir  # noqa: E402

CORPUS = Path(__file__).resolve().parent / "wasm_link_programs"
CLANG = os.environ.get("CLANG", "clang")
NODE = os.environ.get("NODE", "node")


@dataclass
class Case:
    """One program. Paths in `steps` are relative to the case's directory, and
    names starting with `src:` are in the corpus."""
    name: str
    steps: list
    output: str
    host: str = "src:c/host.mjs"
    modules: tuple = ("out.wasm",)
    args: tuple = ()
    status: int = 0
    # Text that must be in standard error.
    error: str = ""
    # Whether the last step has to fail, instead of the program running.
    rejected: bool = False
    # Whether the module needs 64-bit tables or `try_table`, which Node 22 lacks.
    modern: bool = False


def clang(*args, target="wasm32-unknown-unknown"):
    """Compile and link without a C library."""
    return ["clang", f"--target={target}", "-nostdlib", "-Wall", "-Werror", *args]


def wasi(*args, driver="clang"):
    return [driver, "--target=wasm32-wasi", "--sysroot=/usr", "-Wall", "-Werror", *args]


def rust(*args, target="wasm32-unknown-unknown"):
    return ["rustc", "--edition=2024", f"--target={target}", "-Dwarnings", *args]


def wl(*args):
    return "-Wl," + ",".join(args)


OUT = ("-o", "out.wasm")
RUN = wl("--no-entry", "--export=run")


def freestanding():
    yield Case("c-tiny", [clang("-O2", "src:c/tiny.c", wl("--no-entry", "--export=answer"), *OUT)],
               "c/tiny.out", "src:c/tiny.mjs")
    files = ("src:c/files.c", "src:c/files2.c")
    variants = {
        "O0": ["-O0"], "O2": ["-O2"], "Oz": ["-Oz"], "debug": ["-O1", "-g"],
        "stripped": ["-O2", "-g", wl("--strip-all")],
        "sections": ["-O2", "-ffunction-sections", "-fdata-sections", wl("--gc-sections", "-O2")],
        "everything": ["-O1", wl("--no-gc-sections", "--export-dynamic", "--no-merge-data-segments")],
        "compressed": ["-O2", wl("--compress-relocations", "--strip-debug")],
        "stack": ["-O1", wl("-z", "stack-size=131072", "--no-stack-first", "--global-base=4096",
                            "--initial-memory=1048576", "--max-memory=2097152")],
        "table": ["-O1", wl("--table-base=100", "--export-table", "--build-id")],
    }
    for name, flags in variants.items():
        yield Case(f"c-files-{name}", [clang(*flags, *files, RUN, *OUT)], "c/files.out")
    yield Case("c-files-relocatable", [
        clang("-O1", "-c", *files),
        clang("-r", "files.o", "files2.o", "-o", "joined.o"),
        clang("joined.o", RUN, *OUT)], "c/files.out")

    members = [clang("-O1", "-c", "src:c/archive.c", *(f"src:c/member{n}.c" for n in range(1, 5)))]
    # The second member stands before the first, which needs it.
    objects = ["member2.o", "member3.o", "member1.o", "member4.o"]
    yield Case("c-archive", [*members, ["llvm-ar", "rcs", "libmembers.a", *objects],
                             clang("archive.o", "-L.", "-lmembers", *OUT)], "c/archive.out")
    yield Case("c-archive-thin", [*members, ["llvm-ar", "rcsT", "libmembers.a", *objects],
                                  clang("libmembers.a", "archive.o", *OUT)], "c/archive.out")
    yield Case("c-archive-lazy", [*members, clang("archive.o", wl("--start-lib"), *objects, wl("--end-lib"), *OUT)],
               "c/archive.out")
    yield Case("c-archive-whole", [
        *members, ["llvm-ar", "rcs", "libmembers.a", "member1.o", "member2.o", "member4.o"],
        clang(wl("--whole-archive"), "libmembers.a", wl("--no-whole-archive"), "archive.o", *OUT)], "c/archive.out")
    for level in ("-O0", "-O2"):
        yield Case(f"c-weak{level}", [clang(level, "src:c/weak.c", "src:c/weak2.c", RUN, *OUT)], "c/weak.out")
    yield Case("c-imports", [clang(
        "-O1", "src:c/imports.c", *OUT, wl("--no-entry", "--import-memory", "--initial-memory=131072",
                                           "--allow-undefined", "--export-table", "--growable-table"))],
               "c/imports.out", "src:c/imports.mjs")
    yield Case("c-wrap", [clang("-O1", "src:c/wrap.c", "src:c/wrap2.c", wl("--wrap=real"), *OUT)], "c/wrap.out")
    yield Case("c-gc", [clang("-O1", "src:c/gc.c", RUN, *OUT)], "c/gc.out")
    yield Case("c-features", [clang(
        "-O2", "-msimd128", "-mtail-call", "-mreference-types", "-mbulk-memory", "-mnontrapping-fptoint",
        "src:c/features.c", RUN, wl("--export=keep", "--export=fetch"), *OUT)],
               "c/features.out", "src:c/features.mjs")
    yield Case("c-customs", [clang("-O1", "src:c/customs.c", "src:c/customs2.c", *OUT,
                                   wl("--no-entry", "--export=answer", "--export=another"))],
               "c/customs.out", "src:c/customs.mjs")
    yield Case("c-mismatch", [clang("-O1", "src:c/mismatch.c", "src:c/mismatch2.c", RUN, wl("--export=wrong"), *OUT)],
               "c/mismatch.out")
    for level in ("-O0", "-O2"):
        # LLD 23 always makes 64-bit tables, whose indices Clang 18 gets wrong.
        # The pinned Rust has a newer LLVM.
        yield Case(f"c-wasm64{level}", [
            clang(level, "-S", "-emit-llvm", "-c", *files, target="wasm64-unknown-unknown"),
            *(["llc", level, "-filetype=obj", f"{name}.ll", "-o", f"{name}.o"] for name in ("files", "files2")),
            clang("files.o", "files2.o", RUN, *OUT, target="wasm64-unknown-unknown")], "c/files.out", modern=True)


def rejected():
    answer = wl("--no-entry", "--export=answer")
    yield Case("reject-undefined", [clang("src:c/undefined.c", answer, *OUT)], "", error="nowhere", rejected=True)
    yield Case("reject-duplicate", [clang("src:c/tiny.c", "src:c/twice.c", answer, *OUT)], "",
               error="answer", rejected=True)
    yield Case("reject-entry", [clang("src:c/tiny.c", *OUT)], "", error="_start", rejected=True)
    yield Case("reject-export", [clang("src:c/tiny.c", wl("--no-entry", "--export=absent"), *OUT)], "",
               error="absent", rejected=True)
    yield Case("reject-mismatch", [clang("-O1", "src:c/mismatch.c", "src:c/mismatch2.c", RUN,
                                         wl("--fatal-warnings"), *OUT)], "", error="helper", rejected=True)
    # LLD demangles names.
    yield Case("reject-vtable", [clang("src:cxx/missing.cc", answer, *OUT)], "", error="Missing", rejected=True)
    yield Case("reject-duplicate-function", [
        clang("-c", "src:cxx/classes3.cc"), clang("classes3.o", "src:cxx/classes3.cc", wl("--no-entry"), *OUT)], "",
               error="replaceable", rejected=True)
    yield Case("reject-shared-memory", [clang("src:c/tiny.c", answer, *OUT, wl("--shared-memory", "--max-memory=131072"))],
               "", error="atomics", rejected=True)


def hosted():
    library = ("src:wasi/library.c", "src:wasi/words.c")
    for name, flags in {"O0": ["-O0"], "O2": ["-O2"], "Oz": ["-Oz"], "debug": ["-g"], "stripped": ["-O1", "-s"]}.items():
        yield Case(f"wasi-{name}", [wasi(*flags, *library, *OUT)], "wasi/library.out", "wasi",
                   args=("one", "two words"), status=3)
    yield Case("wasi-reactor", [wasi("-mexec-model=reactor", "-O1", "src:wasi/reactor.c", *OUT)],
               "wasi/reactor.out", "wasi", args=("sum", "say"))
    yield Case("wasi-trap", [wasi("-O1", "src:wasi/trap.c", *OUT)], "wasi/trap.out", "wasi", status=134)

    def cxx(*args):
        return wasi("-std=c++20", *args, driver="clang++")
    for name, flags in {"O0": ["-O0"], "O2": ["-O2"], "debug": ["-O1", "-g"]}.items():
        yield Case(f"cxx-{name}", [cxx("-fwasm-exceptions", *flags, "src:cxx/program.cc",
                                       "src:cxx/other.cc", "src:cxx/throw_runtime.cc", *OUT)],
                   "cxx/program.out", "wasi", status=4)
    for level in ("-O0", "-O2"):
        yield Case(f"cxx-exceptions{level}", [cxx(
            level, "-fwasm-exceptions", "src:cxx/throw.cc", "src:cxx/throw2.cc", "src:cxx/throw_runtime.cc", *OUT)],
                   "cxx/throw.out", "wasi")
        # `try_table`, which Clang 18 cannot write.
        yield Case(f"cxx-try-table{level}", [
            cxx(level, "-fwasm-exceptions", "-emit-llvm", "-c", "src:cxx/throw.cc", "src:cxx/throw2.cc"),
            *(["llc", level, "-filetype=obj", "-wasm-enable-eh", "-exception-model=wasm", "-wasm-use-legacy-eh=false",
               f"{name}.bc", "-o", f"{name}.o"] for name in ("throw", "throw2")),
            cxx(level, "-fwasm-exceptions", "throw.o", "throw2.o", "src:cxx/throw_runtime.cc", *OUT)],
                   "cxx/throw.out", "wasi", modern=True)

    # Ubuntu's libc++ throws, so even programs that do not need the functions for that.
    classes = ("classes", "classes2", "classes3", "throw_runtime")
    sources = [f"src:cxx/{name}.cc" for name in classes]
    objects = [f"{name}.o" for name in classes]
    flags = {"O0": ["-O0"], "O2": ["-O2"], "Oz": ["-Oz", wl("--compress-relocations", "--strip-all")],
             "sections": ["-O1", "-ffunction-sections", "-fdata-sections", wl("--no-merge-data-segments")],
             "everything": ["-O1", "-g", wl("--no-gc-sections", "--export-dynamic")]}
    for name, options in flags.items():
        yield Case(f"cxx-classes-{name}", [cxx("-fwasm-exceptions", *options, *sources, *OUT)], "cxx/classes.out", "wasi")
    compiled = cxx("-O1", "-g", "-fwasm-exceptions", "-c", *sources)
    yield Case("cxx-classes-relocatable", [
        compiled, clang("-r", *objects[:3], "-o", "joined.o"), cxx("joined.o", objects[3], *OUT)], "cxx/classes.out", "wasi")
    yield Case("cxx-archive", [
        cxx("-O1", "-fwasm-exceptions", "-c", "src:cxx/throw.cc", "src:cxx/throw2.cc", "src:cxx/throw_runtime.cc"),
        ["llvm-ar", "rcs", "libthrow.a", "throw_runtime.o", "throw2.o"],
        cxx("throw.o", "-L.", "-lthrow", *OUT)], "cxx/throw.out", "wasi")
    yield Case("cxx-reactor", [cxx("-mexec-model=reactor", "-O1", "-fwasm-exceptions", "src:cxx/reactor.cc",
                                   "src:cxx/throw_runtime.cc", *OUT)], "cxx/reactor.out", "wasi", args=("size", "next", "next"))
    for level in ("-O0", "-O2"):
        yield Case(f"cxx-foreign{level}", [clang(
            level, "-fwasm-exceptions", "src:cxx/foreign.cc", *OUT, wl("--no-entry", "--export-dynamic"))],
                   "cxx/foreign.out", "src:cxx/foreign.mjs")
        # `--import-undefined` and the exported table are what emcc asks for.
        yield Case(f"cxx-invoke{level}", [clang(
            level, "-fexceptions", "-mllvm", "-enable-emscripten-cxx-exceptions", "src:cxx/invoke.cc", RUN, *OUT,
            wl("--export=setThrew", "--import-undefined", "--export-table", "--growable-table"))], "cxx/invoke.out", "src:cxx/invoke.mjs")


def rusty():
    def program(*args):
        return rust(*args, "src:rust/program.rs", *OUT, target="wasm32-wasip1")
    variants = {"O0": [], "O2": ["-Copt-level=2"], "small": ["-Copt-level=s", "-Cstrip=symbols"], "debug": ["-g"],
                "lto": ["-Clto=fat", "-Copt-level=1"], "one-unit": ["-Ccodegen-units=1", "-Copt-level=1"]}
    for name, flags in variants.items():
        yield Case(f"rust-{name}", [program(*flags)], "rust/program.out", "wasi", args=("one", "two"), status=3)
    yield Case("rust-panic", [program("-Copt-level=1")], "rust/panic.out", "wasi", status=134,
               error="index out of bounds: the len is 0 but the index is 1")

    for name, flags in {"O0": [], "O2": ["-Copt-level=2"], "simd": ["-Copt-level=2", "-Ctarget-feature=+simd128"]}.items():
        yield Case(f"rust-cdylib-{name}", [rust("--crate-type=cdylib", *flags, "src:rust/library.rs", *OUT)],
                   "rust/library.out", "src:rust/library.mjs")
    # Every export runs the constructors, unless `__wasm_call_ctors` is an export too.
    for name, flags in {
            "O0": ["-Csymbol-mangling-version=v0", "-g"], "O2": ["-Copt-level=2"],
            "all": [f"-Clink-arg={a}" for a in ("--export-all", "--export-table", "--growable-table", "--max-memory=4194304")],
            "dead": ["-Clink-dead-code", "-Clink-arg=--no-stack-first", "-Clink-arg=-zstack-size=65536"]}.items():
        yield Case(f"rust-sections-{name}", [rust("--crate-type=cdylib", *flags, "src:rust/sections.rs", *OUT)],
                   "rust/sections-all.out" if name == "all" else "rust/sections.out", "src:rust/sections.mjs")
    for level in (0, 2):
        yield Case(f"rust-core-O{level}", [rust("--crate-type=cdylib", f"-Copt-level={level}", "src:rust/core.rs", *OUT,
                                               target="wasm32v1-none")], "rust/core.out", "src:rust/core.mjs")
        yield Case(f"rust-component-O{level}", [rust(f"-Copt-level={level}", "src:rust/component.rs", *OUT,
                                                    target="wasm32-wasip2")], "rust/component.out", "src:rust/component.mjs")
    yield Case("rust-staticlib", [
        rust("--crate-type=staticlib", "-Copt-level=1", "src:rust/library.rs", "-o", "liblibrary.a"),
        clang("-O1", "src:rust/caller.c", "liblibrary.a", *OUT, wl("--no-entry", "--export=describe", "--export=fail"))],
               "rust/staticlib.out", "src:rust/library.mjs")
    yield Case("rust-crates", [
        wasi("-O1", "-c", "src:rust/native.c"), ["llvm-ar", "rcs", "libnative.a", "native.o"],
        rust("--crate-type=rlib", "--crate-name=dep", "src:rust/dep.rs", "-L.", "-lstatic=native",
             "-o", "libdep.rlib", target="wasm32-wasip1"),
        rust("--extern=dep=libdep.rlib", "src:rust/app.rs", *OUT, target="wasm32-wasip1")], "rust/app.out", "wasi")


def threaded():
    for level in ("-O0", "-O2"):
        yield Case(f"threads-c{level}", [clang(
            level, "-matomics", "-mbulk-memory", "-mmutable-globals", "src:threads/workers.c", *OUT,
            wl("--no-entry", "--shared-memory", "--import-memory", "--initial-memory=2097152", "--max-memory=4194304",
               "--export=__stack_pointer"))], "threads/workers.out", "src:threads/workers.mjs")
    for name, flags in {"O0": [], "O2": ["-Copt-level=2"]}.items():
        yield Case(f"threads-rust-{name}", [rust(*flags, "src:rust/threads.rs", *OUT, target="wasm32-wasip1-threads")],
                   "rust/threads.out", "wasi")


def shared():
    pic = ("-fPIC", "-mmutable-globals", "-fvisibility=hidden")
    for level in ("-O0", "-O2"):
        yield Case(f"shared{level}", [
            clang(level, *pic, "-shared", "src:shared/library.c", "-o", "library.wasm",
                  wl("--experimental-pic", "--entry=__wasm_call_ctors", "--unresolved-symbols=import-dynamic")),
            clang(level, *pic, "src:shared/main.c", "library.wasm", *OUT,
                  wl("--experimental-pic", "-pie", "--no-entry", "--export-dynamic", "--import-memory", "--import-table",
                     "--unresolved-symbols=import-dynamic"))],
                   "shared/main.out", "src:shared/host.mjs", ("out.wasm", "library.wasm"))


def cases():
    for group in (freestanding, rejected, hosted, rusty, threaded, shared):
        yield from group()


def tool(name):
    """Find LLVM's tools beside Clang, or among those of the pinned Rust."""
    if name == "clang":
        return CLANG
    if name == "clang++":
        path = Path(CLANG)
        return str(path.with_name(path.name.replace("clang", "clang++", 1)))
    return str(rust_tools() / name)


def rust_tools():
    out = subprocess.run(["rustc", "--print", "target-libdir"], cwd=ROOT, check=True, capture_output=True, text=True)
    return Path(out.stdout.strip()).parent / "bin"


def corpus(word):
    return re.sub(r"^src:", f"{CORPUS}/", word)


def run(args, where, env):
    return subprocess.run(args, cwd=where, env=env, capture_output=True, text=True, timeout=300,
                          stdin=subprocess.DEVNULL)


def build(case, linker, where, tools, paths, env):
    """Run the drivers. Return the last one's result."""
    for i, step in enumerate(case.steps):
        args = [paths.get(step[0], step[0]), *map(corpus, step[1:])]
        if "--target=wasm32-wasip2" in step:
            args.append(f"-Clink-arg=--wasm-ld-path={tools}/wasm-ld")
        elif step[0] == "rustc":
            args += [f"-Clinker={tools}/wasm-ld", "-Clinker-flavor=wasm-ld"]
        elif step[0].startswith("clang") and "-c" not in step:
            args.insert(1, f"-fuse-ld={tools}/wasm-ld")
        result = run(args, where, env)
        final = i + 1 == len(case.steps)
        if result.returncode and not (final and case.rejected):
            raise AssertionError(f"{linker}: {' '.join(args)}\nexited with {result.returncode}\n"
                                 f"{result.stdout[-2000:]}{result.stderr[-4000:]}")
    return result


# Two files of this case call a function with different types.
OUTSIDE = {"c-mismatch"}


def audit(case, linker, where):
    """Check each final module against the command that the driver ran."""
    claim = Path(os.environ.get("LEAN_PATH", ""), "WasmLinkClaimMain")
    if not claim.is_file():
        return
    for place in sorted(where.glob("link-*")):
        args = json.loads((place / "command.json").read_text())
        args = args[2:] if args[:1] == ["-flavor"] else args
        if "-r" in args:
            continue
        result = run([claim, args[args.index("-o") + 1], *args], place, None)
        expected = "outside" if case.name in OUTSIDE else "right"
        assert result.stdout.startswith(expected), f"{linker}: not {expected}: {result.stdout}{result.stderr}"


def check(case, linkers, root, paths, modern):
    """Link one case with every linker and compare what the programs do."""
    interfaces = {}
    for linker, path in linkers.items():
        where = root / case.name / linker
        tools = where / "tools"
        tools.mkdir(parents=True)
        recorder = tools / "wasm-ld"
        command = shlex.join([sys.executable, str(CORPUS / "record.py"), str(where), str(path)])
        recorder.write_text(f'#!/bin/sh\nexec {command} "$@"\n')
        recorder.chmod(0o755)
        env = {**os.environ, "TMPDIR": str(where), "NODE_NO_WARNINGS": "1", "RUSTUP_TOOLCHAIN": paths["toolchain"]}
        result = build(case, linker, where, tools, paths, env)
        assert list(where.glob("link-*")), f"{linker}: no driver called the linker"
        if case.rejected:
            assert result.returncode, f"{linker} accepted the link"
            assert case.error in result.stderr, f"{linker}: {case.error!r} is not in\n{result.stderr}"
            continue
        audit(case, linker, where)
        if case.modern and not modern:
            continue
        result = run([NODE, CORPUS / "run.mjs", where / "interface.json", corpus(case.host),
                      *case.modules, *case.args], where, env)
        expected = (CORPUS / case.output).read_text()
        assert result.stdout == expected and result.returncode == case.status and case.error in result.stderr, \
            (f"{linker}: exited with {result.returncode}, expected {case.status} and {case.output}\n"
             f"{result.stdout[-3000:]}{result.stderr[-3000:]}")
        interfaces[linker] = json.loads((where / "interface.json").read_text())
    for linker, interface in interfaces.items():
        assert interface == interfaces["lld"], \
            f"{linker} imports or exports other names than LLD\n{interface}\n{interfaces['lld']}"


def bald():
    """Bald from scripts/check-lean-formats.py, or built from this checkout."""
    if where := os.environ.get("BALD_DIR"):
        return Path(where, "wasm-ld")
    result = subprocess.run(["cargo", "build", "--locked", "-p", "bald-wasm", "--no-default-features",
                             "--message-format=json-render-diagnostics"], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if result.returncode:
        sys.exit("cannot build bald-wasm")
    built = [m["executable"] for m in map(json.loads, result.stdout.splitlines()) if m.get("executable")]
    return Path(built[-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--bald", type=Path, help="Bald's linker, instead of building it")
    parser.add_argument("--linker", action="append", default=[], metavar="NAME=PATH", help="test this linker too")
    parser.add_argument("--only", default="", help="run the cases whose names contain this text")
    parser.add_argument("--keep", type=Path, help="work in this new directory and leave the files there")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    args = parser.parse_args()

    work = [c for c in cases() if args.only in c.name]
    if not work:
        sys.exit("no matching case")
    linkers = {"lld": Path(os.environ.get("LLD_DIR") or reference_lld_dir(), "wasm-ld"), "bald": (args.bald or bald()).absolute()}
    if lean := os.environ.get("LEAN_PATH"):
        linkers["lean"] = Path(lean, "WasmLinkMain")
    for item in args.linker:
        name, _, path = item.partition("=")
        linkers[name] = Path(path).absolute()
    for target in ("wasm32-unknown-unknown", "wasm32-wasip1", "wasm32-wasip1-threads", "wasm32-wasip2", "wasm32v1-none"):
        if not (rust_tools().parents[1] / target).is_dir():
            sys.exit(f"missing Rust target: rustup target add {target}")
    if not Path("/usr/lib/wasm32-wasi/libc++.a").is_file():
        sys.exit("missing WASI libraries: apt-get install wasi-libc libc++-18-dev-wasm32 "
                 "libc++abi-18-dev-wasm32 libclang-rt-18-dev-wasm32")
    for name, path in linkers.items():
        if not path.is_file():
            sys.exit(f"missing linker {name}: {path}")
    paths = {name: tool(name) for name in ("clang", "clang++", "llvm-ar", "llc")}
    # The cases run outside the checkout, where its toolchain file has no effect.
    paths["toolchain"] = re.search(r'channel = "(.*)"', (ROOT / "rust-toolchain.toml").read_text())[1]
    # A module that only has a 64-bit table. Node 24 was the first with those and `try_table`.
    probe = "WebAssembly.validate(Uint8Array.of(0,97,115,109,1,0,0,0,4,4,1,112,4,0)) || process.exit(1)"
    modern = subprocess.run([NODE, "-e", probe]).returncode == 0
    if not modern and any(c.modern for c in work):
        if os.environ.get("CI"):
            sys.exit(f"{NODE} lacks 64-bit tables")
        print(f"{NODE} lacks 64-bit tables, so wasm64 programs and `try_table` are linked but not run")

    with tempfile.TemporaryDirectory(prefix="wasm-programs-") as temporary:
        root = args.keep.resolve() if args.keep else Path(temporary)
        root.mkdir(exist_ok=True)
        failed = 0
        with ThreadPoolExecutor(args.jobs) as pool:
            jobs = [(c, pool.submit(check, c, linkers, root, paths, modern)) for c in work]
            for case, job in jobs:
                if error := job.exception():
                    failed += 1
                    print(f"FAILED {case.name}: {error or repr(error)}", file=sys.stderr, flush=True)
    if failed:
        sys.exit(f"{failed} of {len(work)} cases failed")
    counts = {name: len(work) for name in linkers}
    print("WebAssembly programs that behaved as recorded: " + ", ".join(f"{n} with {name}" for name, n in counts.items()))


if __name__ == "__main__":
    main()
