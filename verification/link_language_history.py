"""Replace a throwing library under an unchanged caller, including both unwind personalities."""
from contextlib import chdir
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_exceptions import CLIENT, LIBRARY, compile_cpp
from link_libc import ARGS
from link_libc_interop import CPP, RUST
from link_libc_throw import execute
from link_reference_tools import require, run
from link_repair_cli import History


SONAME = "libexception.so"


def native(folder, inputs):
    warm = folder.name == "warm"
    env = dict(os.environ, BALD_CACHE=str(Path("cache").resolve()) if warm else "0",
               BALD_INTERNAL_REPLACE_SPACING="0", DEBUGINFOD_URLS="")
    command = ["g++", "-B./bin/", "-shared", "-Wl,--no-fork,--threads=1,--stats,--build-id=none",
               "-Wl,--incremental" if warm else "-Wl,--no-incremental",
               "-Wl,-soname," + SONAME, "-o", folder / SONAME, *inputs]
    p = subprocess.run(command, text=True, capture_output=True, env=env, timeout=60)
    require(not p.returncode, p.stderr)
    fast = re.search(r"bald: (patch|replace|null)-link:", p.stderr)
    if fast:
        require(warm, "reused a cold link")
        return fast[1]
    require(re.search(r"bald:\s+write:", p.stderr), p.stderr)
    return "full"


def cpp():
    compile_cpp("g++", "client.o", CLIENT, "-fPIE")
    for value in (42, 42, 43, 57, 42, 42):
        body = LIBRARY.replace("{x}}", "{x+" + str(value-42) + "}}")
        compile_cpp("g++", "library.o", body, "-fPIC", "-ffunction-sections")
        yield ["library.o"], ["library.o"], [1, value]


def rust():
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    # Keep both threads' checks for the C++ throws, Rust panics and cleanups.
    # After joining, return another panic's payload through the C++ wrapper.
    body = CPP.read_text().replace("int main()", 'extern "C" int entry()')
    compile_cpp("g++", "cpp.o", body.replace("? 42 : 4", "? catch_rust(2) : 4"), "-fPIC")
    run("gcc", "-O2", "-fPIE", "-c", "-x", "c", "-", "-o", "client.o",
        source="extern int entry(void); int main(void){return entry();}")
    for value in (51, 51, 73, 86, 51, 51):
        source = RUST.read_text().replace("42u32", f"if fail == 1 {{ 42 }} else {{ {value}u32 }}")
        source = source.replace("Err(_) =>", f"Err(e) if e.downcast_ref::<u32>() == Some(&{value})"
                                f" => {value}, Err(_) =>")
        Path("lib.rs").write_text(source)
        run("rustc", "--edition=2024", "--crate-type=lib", "-Copt-level=2", "-Cprefer-dynamic",
            "-Cpanic=unwind", "-Crelocation-model=pic", "--emit=obj", "lib.rs", "-o", "rust.o")
        files = ["rust.o", "cpp.o"]
        yield (["-rpath", libdir, "--rust-std", runtime, *files],
               ["-Wl,-rpath," + str(libdir), *files, runtime, "-lgcc_s", "-pthread"], [value])


def check(ref, bald, edits):
    Path("bin").mkdir()
    Path("bin/ld").symlink_to(bald)
    warm, cold, lean = map(Path, ("warm", "cold", "lean"))
    for folder in (warm, cold, lean):
        folder.mkdir()
    history = History(ref)
    last, routes = None, []
    for args, inputs, expected in edits():
        args = ["-shared", "-soname", SONAME, *args]
        if last is not None and last != expected:
            run(ref, "--check", history.prior, *args, failure="uncaught exception")
        repaired = history.edit(args, same=last == expected)
        shutil.copyfile(repaired, lean / SONAME)
        native(cold, inputs)
        route = native(warm, inputs)
        if last is None:
            require(route == "full", route)
            if edits is cpp:
                run(ref, "-o", "app", "-rpath", "$ORIGIN", *ARGS, "client.o", "--as-needed", lean / SONAME)
            else:
                run("gcc", "-pie", "-B./bin/", "-Wl,-rpath,$ORIGIN", "-o", "app", "client.o", cold / SONAME)
            for folder in (warm, cold, lean):
                shutil.copy("app", folder / "app")
        elif last == expected:
            require(route == "null", route)
        else:
            require(route in ("replace", "patch"), route)
        routes.append(route)
        for folder in (warm, cold, lean):
            execute(folder / "app", expected)
        last = expected
    # A byte-identical request must still repair a damaged unwind index.
    old = bytearray(history.prior.read_bytes())
    old[sections(old)[".eh_frame_hdr"][0]] ^= 1
    history.prior.write_bytes(old)
    run(ref, "--check", history.prior, *args, failure="uncaught exception")
    require(history.edit(args).read_bytes() == (lean / SONAME).read_bytes(), "lost unwind data")
    print(f"Unwound through {edits.__name__} updates {routes} and recovered a damaged frame index")


if __name__ == "__main__":
    reference, linker = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    for case in (cpp, rust):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            check(reference, linker, case)
