"""Call versioned application libraries from C and during C++ and Rust cleanup."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import tempfile

from link_libc_cxx import FLAGS, SOURCE
from link_libc_rust import SOURCE as RUST_SOURCE
from link_reference_tools import compare_file, hosted, require, run, versioned


API = """
extern int step(int);
int previous(int x) { return step(x)+1; }
int current(int x) { return 2*step(x); }
__asm__(".symver previous,op@APP_1,remove");
__asm__(".symver current,op@@APP_2,remove");
"""

CLIENT = r"""
#include <stdio.h>
extern int old(int), op(int);
__asm__(".symver old,op@APP_1");
int main(void) {
    int answer = op(old(10));
    printf("answer=%d\n", answer);
    return answer;
}
"""

# The first call to op can occur during phase two of exception unwinding.
CXX = 'extern "C" int op(int) noexcept;\n' + SOURCE.replace("cleaned + 1", "op(16)")
LIBRARY = "lib/libapp.so"
LEAF = "lib/libstep.so"


def libraries(ref):
    Path("lib").mkdir()
    run("gcc", "-O2", "-fPIC", "-x", "c", "-c", "-o", "step.o", "-",
        source="int step(int x) { return x+5; }")
    run(ref, "-o", LEAF, "-shared", "-soname", "libstep.so", versioned("STEP_1"), "step.o")
    run("gcc", "-O2", "-fPIC", "-x", "c", "-c", "-o", "api.o", "-", source=API)
    Path("app.map").write_text("APP_1 { global: op; };\nAPP_2 { global: op; } APP_1;\n")
    run(ref, "-o", LIBRARY, "--version-script=app.map", "-rpath", "$ORIGIN", "-shared",
        "-soname", "libapp.so", "api.o", LEAF)


def exercise(path, cleanup, trace=False):
    tests = [([], 57, ""), (["throw"], 42, "")] if cleanup else [([], 42, "answer=42\n")]
    for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        for args, status, output in tests:
            env = {"LD_DEBUG": "bindings", **mode} if trace else mode
            result = subprocess.run([Path(path).resolve(), *args], cwd="lib", env=env,
                                    capture_output=True, text=True, timeout=10)
            require((result.returncode, result.stdout) == (status, output), result)
            if trace:
                rows = [s for s in result.stderr.splitlines() if "binding file" in s]
                # The wrapper keeps its own lazy policy even in a -z now executable.
                steps = 2 if not cleanup and "LD_BIND_NOT" in mode else 1
                for lib, version, count in [(LIBRARY, "APP_1", int(not cleanup)), (LIBRARY, "APP_2", 1),
                                            (LEAF, "STEP_1", steps)]:
                    hits = [r for r in rows if lib in r and f"[{version}]" in r]
                    require(len(hits) == count, (path, mode, version, hits))
            else:
                require(not result.stderr, result)


def client(ref, bald, name, runtime=None):
    cleanup = name != "c"
    tool = "g++" if name == "cxx" else "gcc"
    obj = name + ".o"
    search = "$ORIGIN/lib" + (":" + str(runtime.parent) if runtime else "")
    extra = [runtime] if runtime else []
    args = hosted("-rpath", search, "-rpath-link", "lib", obj, *extra, LIBRARY)
    for mode in ["lazy", "now"]:
        path = f"{name}-{mode}"
        run(ref, "-o", path, *args, "-z", mode)
        compare_file(ref, path, *args, "-z", mode)
        tags = run("readelf", "-Wd", path)
        needed = [line.split("[")[1].split("]")[0] for line in tags.splitlines() if "(NEEDED)" in line]
        require("libc.so.6" in needed and "libapp.so" in needed and "libstep.so" not in needed, needed)
        rels = run("readelf", "-Wr", path)
        kind = "R_X86_64_GLOB_DAT" if runtime else "R_X86_64_JUMP_SLOT"
        require(sum(kind in s and "op@APP_2" in s for s in rels.splitlines()) == 1, rels)
        require(("op@APP_1" in rels) == (name == "c"), rels)
        exercise(path, cleanup, trace=True)

    for compiler in [["-fuse-ld=bfd"]] + ([["-B./bin/"]] if bald else []):
        libs = [runtime, "-lgcc_s"] if runtime else []
        run(tool, *compiler, "-pie", f"-Wl,-rpath,{search},-rpath-link,lib",
            "-o", "other", obj, *libs, LIBRARY)
        exercise("other", cleanup)


def interposition(ref):
    # An unrelated definition leaves the answer unchanged. Replacing the
    # direct import returns 33. Replacing step gives current(x) = 2*33.
    for symbol, version, answer in [("unrelated", "APP_2", 42), ("op", "APP_2", 33),
                                     ("step", "STEP_1", 66)]:
        preload = Path(symbol + ".so").resolve()
        run("gcc", "-O2", "-fPIC", "-x", "c", "-c", "-o", "extra.o", "-",
            source=f"int {symbol}(int x) {{ return 33; }}")
        run(ref, "-o", preload, "-shared", "-soname", preload.name, versioned(version), "extra.o")
        for name in ["c", "cxx", "rust"]:
            args, output = ([], f"answer={answer}\n") if name == "c" else (["throw"], "")
            for mode in ["lazy", "now"]:
                path = Path(f"{name}-{mode}").resolve()
                env = {"LD_PRELOAD": str(preload), "LD_DEBUG": "bindings"}
                result = subprocess.run([path, *args], cwd="lib", env=env, capture_output=True,
                                        text=True, timeout=10)
                require((result.returncode, result.stdout) == (answer, output),
                        (path, symbol, result.returncode, result.stdout))
                rows = [line for line in result.stderr.splitlines()
                        if "binding file" in line and f"[{version}]" in line]
                target = LIBRARY if symbol == "unrelated" else str(preload)
                require(len(rows) == 1 and target in rows[0], (path, symbol, rows))


def invalid(ref):
    def args(*libs):
        return hosted("-rpath", "$ORIGIN/lib", "-rpath-link", "lib", "c.o", *libs)

    run(ref, "-o", "bad", *args(LEAF), failure="undefined reference to `op")
    compare_file(ref, "c-lazy", *args(LIBRARY, LEAF), failure="different libraries")
    # Correct identity and version, missing the function used by libapp.
    run("gcc", "-x", "c", "-fPIC", "-c", "-o", "stale.o", "-", source="int other(void){return 3;}")
    run(ref, "-o", "stale.so", "-shared", "-soname", "libstep.so", versioned("STEP_1"), "stale.o")
    tool = ref.with_name("SystemLinkRunMain")
    for leaf, reason in [(LEAF, None), ("stale.so", "unresolved application call")]:
        run(tool, "both", "c-lazy", f"--with={LIBRARY}", f"--with={leaf}", "--libc", *args(LIBRARY), failure=reason)
    run(ref, "-o", "reserved.so", "-shared", "-soname", "libc.so.6", "step.o")
    run(ref, "-o", "bad", *args(LIBRARY, "reserved.so"), failure="undefined reference to `__libc_start_main'")
    require(not Path("bad").exists(), "published an invalid application")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    # Resolve rustc and its matching shared library under the repository pin.
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        libraries(ref)
        run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "c.o", "-", source=CLIENT)
        client(ref, bald, "c")
        run("g++", *FLAGS, "-O1", "-x", "c++", "-c", "-o", "cxx.o", "-", source=CXX)
        client(ref, bald, "cxx")
        rust = RUST_SOURCE.read_text().replace(
            "CLEANED.set(CLEANED.get() + 1);", "CLEANED.set(unsafe { op(16) });")
        rust += '\nunsafe extern "C" { fn op(x: i32) -> i32; }\n'
        run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
            "-Crelocation-model=pie", "-Cforce-unwind-tables=n", "--emit=obj", "--crate-name",
            "test_app", "-", "-o", "rust.o", source=rust)
        client(ref, bald, "rust", runtime)
        interposition(ref)
        invalid(ref)
    print("Lean glibc PIEs passed versioned calls, interposition and C++ and Rust cleanup checks")


if __name__ == "__main__":
    main()
