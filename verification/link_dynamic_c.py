"""Link C programs with versioned data, shared pointers and mixed calls through glibc."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_dynamic import damaged
from link_dynamic_objects import compile_c, link
from link_libc import ARGS
from link_reference_tools import require, run


MAIN = r"""
#include <stdio.h>
extern long compute_value(void);
int main(int argc, char **argv) {
    if (argc != 2 || argv[1][0] != 'x') return 1;
    long result = compute_value();
    printf("result=%ld\n", result);
    return result;
}
"""

WORKER = """
extern long balances[2], move_funds(long);
long *selected = &balances[1];
static long visits;
long compute_value(void) {
    if (++visits != 1 || selected != &balances[1]) return 3;
    *selected += visits;
    return move_funds(balances[1]);
}
"""

LIB = "lib/accounts.so"
LEAF = "lib/rate.so"


def libraries(ref, cc):
    Path("lib").mkdir()
    compile_c(cc, "rate.o", "long conversion(long value) {return value*2;}")
    link(ref, LEAF, ["-shared", "-soname", "rate.so", "--version", "RATE", "rate.o"])
    compile_c(cc, "funds.o", "long balances[2]={0,20};")
    compile_c(cc, "move.o", """
        extern long conversion(long);
        long move_funds(long n) {return conversion(n);}
    """)
    link(ref, LIB, ["-rpath", "$ORIGIN", "-shared", "-soname", "accounts.so", "--version", "BANK",
                    "move.o", LEAF, "funds.o"])
    for name, v, code in [
        ("data", "BANK", "long balances[2]={0,30};"),
        ("function", "BANK", "long move_funds(long n){return 40+n;}"),
        ("leaf", "RATE", "long conversion(long n){return 3*n;}"),
    ]:
        compile_c(cc, name+".o", code)
        link(ref, name+".so", ["-shared", "-soname", name+".so", "--version", v, name+".o"])


def exercise(path):
    for env in [{}, {"LD_BIND_NOT": "1"}, {"LD_BIND_NOW": "1"}]:
        for lib, expected in [(None, 42), ("data", 62), ("function", 61), ("leaf", 63)]:
            preload = {"LD_PRELOAD": str(Path(lib+".so").resolve())} if lib else {}
            p = subprocess.run([path, "x"], env={**env, **preload}, cwd="/", text=True,
                               capture_output=True, timeout=10)
            require((p.returncode, p.stdout, p.stderr) == (expected, f"result={expected}\n", ""),
                    (path, lib, env, p))


def check(ref, out, args):
    link(ref, out, args)
    rels = run("readelf", "-Wr", out).splitlines()
    for name, kind in [("balances@BANK", "64"), ("balances@BANK", "GLOB_DAT"),
                       ("move_funds@BANK", "GLOB_DAT"), ("__libc_start_main", "JUMP_SLOT")]:
        found = [r for r in rels if name in r and "R_X86_64_"+kind+" " in r]
        require(len(found) == 1 and (kind != "64" or found[0].endswith(" + 8")), rels)
    require(not any("JUMP_SLOT" in r and "compute_value" in r for r in rels), rels)
    tags = run("readelf", "-Wd", out)
    needed = [r.split("[")[1].split("]")[0] for r in tags.splitlines() if "(NEEDED)" in r]
    require(needed == ["libc.so.6", "accounts.so"], tags)
    for section, delta in [(".rela.dyn", 16), (".got", 0), (".rela.plt", 12),
                           (".eh_frame_hdr", 12), (".gnu.version_r", 16)]:
        damaged(ref, out, args, section, delta, "uncaught exception")
    exercise(out)


def programs(ref, bald, cc):
    if bald:
        Path("bin").mkdir()
        Path("bin/ld").symlink_to(bald)
    libraries(ref, cc)
    compile_c(cc, "main.o", MAIN)
    for name, source in [("worker", WORKER), ("both", WORKER+MAIN)]:
        run(cc, "-O2", "-fPIC", "-fno-plt", "-ffunction-sections", "-fdata-sections",
            "-x", "c", "-c", "-o", name+".o", "-", source=source)
    for mode in ["now", "lazy"]:
        args = ["-z", mode, "-rpath", "$ORIGIN/lib", *ARGS]
        for idx, objects in enumerate([["worker.o", LIB, "main.o"], ["main.o", "worker.o", LIB],
                                       ["both.o", LIB]]):
            check(ref, Path(f"lean-{mode}-{idx}").resolve(), [*args, *objects, "--runtime", LEAF])
        for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            out = Path("other").resolve()
            run("gcc", "-pie", option, "-Wl,-rpath,$ORIGIN/lib,-rpath-link,lib,-z,"+mode,
                "-o", out, "worker.o", "main.o", LIB)
            exercise(out)

    args = [*ARGS, "worker.o", "main.o"]
    run(ref, "-o", "bad", *args, LIB, failure="dependency")
    run(ref, "-o", "bad", *args, "--runtime", LIB, LEAF, failure="unresolved import")
    run(ref, "-o", "bad", *args, "main.o", LIB, "--runtime", LEAF, failure="multiple default")
    run(ref, "-o", "bad", *ARGS, "worker.o", LIB, "--runtime", LEAF, failure="missing main")
    require(not Path("bad").exists(), "published a rejected application")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    for cc in ["gcc", args.clang]:
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            programs(ref, bald, cc)
    print("Lean C startup with multi-object PIEs, versioned data and mixed PLT/GOT bindings passed")


if __name__ == "__main__":
    main()
