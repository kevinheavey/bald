"""Run a glibc PIE using local-exec, initial-exec, GD and TLSDESC together."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS, exercise
from link_reference_tls import tls_header
from link_reference_tools import require, rela_entries, run, symbol_name


MAIN = """
#include <pthread.h>
#include <stdlib.h>
extern __thread int x, y, own, count;
extern int *gd_x(void), *desc_x(void), *desc_y(void);
extern int gd_add(int), local(int);
static int *main_x, *main_y;
static int ready;

__attribute__((constructor)) static void init(void) {
    if (x != 37 || y || own != 3 || count) abort();
    main_x = gd_x();
    main_y = desc_y();
    x += 2;
    ready = 1;
}
__attribute__((destructor)) static void done(void) {
    if (x != 42 || y != 3 || own != 5 || count != 1) abort();
}
static int same(void) {
    return &x == gd_x() && &x == desc_x() && &y == desc_y();
}
static void *worker(void *p) {
    if (!same() || gd_x() == main_x || desc_y() == main_y) return 0;
    if (x != 37 || y || own != 3 || count) return 0;
    if (gd_add(9) != 46 || local(7) != 10) return 0;
    if (x != 46 || y != 9 || own != 10 || count != 1) return 0;
    return p;
}
int main(void) {
    if (!ready || !same() || x != 39 || gd_add(3) != 42 || local(2) != 5) return 1;
    pthread_t t;
    void *p;
    if (pthread_create(&t, 0, worker, &t) || pthread_join(t, &p) || p != &t) return 2;
    return x;
}
"""

LOCAL = """
__thread int own = 3;
__thread int count __attribute__((aligned(64)));
int local(int n) { count++; return own += n; }
"""

GENERAL = """
extern __thread int x, y;
int *gd_x(void) { return &x; }
int gd_add(int n) { y += n; return x += n; }
"""

DESC = """
extern __thread int x, y;
int *desc_x(void) { return &x; }
int *desc_y(void) { return &y; }
"""


def build(cc, indirect):
    for obj, tool, flags, source in [
        ("main", cc, ["-fPIE", "-fno-plt"], MAIN),
        ("local", cc, ["-fPIE", "-ftls-model=local-exec"], LOCAL),
        ("general", cc, ["-fPIC", "-fno-plt" if indirect else "-fplt"], GENERAL),
        ("desc", "gcc", ["-fPIC", "-mtls-dialect=gnu2"], DESC),
    ]:
        run(tool, "-O2", "-ffunction-sections", "-fdata-sections", *flags,
            "-x", "c", "-c", "-", "-o", obj+".o", source=source)


def inspect(ref, out, options, indirect):
    run(ref, "--compare-tls", out, *options)
    data = out.read_bytes()
    sec = sections(data)
    _, start, size, length, align = tls_header(data)
    require((size, length, align) == (4, 68, 64), "wrong executable template")
    require(sec[".got.tpoff"][1] == 16, "missing executable IE slots")
    deps = run("readelf", "-Wd", out)
    require(all(name in deps for name in ("libc.so.6", "x.so", "y.so", "ld-linux-x86-64.so.2",
                                          "STATIC_TLS")), "missing ABI dependency")
    expected = {(n, k) for n in (b"x", b"y") for k in (16, 17, 18, 36)}
    changes = [start, sec[".got.tpoff"][0], sec[".text"][0]+23, sec[".init_array"][0]]
    rows = []
    for p, _, kind, idx, _ in rela_entries(data, sec, ".rela.dyn"):
        if kind in (16, 17, 18, 36):
            rows.append((symbol_name(data, sec, idx, True), kind))
            changes.append(p+12)
    require(set(rows) == expected and len(rows) == len(expected), "missing or repeated TLS fixup")
    packed = "pack-relative-relocs" in options
    require((".relr.dyn" in sec) == packed, "unexpected RELR policy")
    require(("GLIBC_ABI_DT_RELR" in run("readelf", "-V", out)) == packed, "missing RELR capability")
    if packed:
        changes.append(sec[".relr.dyn"][0])
    plt = run("readelf", "-Wr", out)
    require("__libc_start_main@GLIBC_2.34" in plt and "__tls_get_addr@GLIBC_2.3" in plt,
            "incorrect ABI symbol versions")
    calls = [(name, kind) for name in (".rela.dyn", ".rela.plt")
             for _, _, kind, idx, _ in rela_entries(data, sec, name)
             if symbol_name(data, sec, idx, True) == b"__tls_get_addr"]
    require(calls == [(".rela.dyn", 6) if indirect else (".rela.plt", 7)], calls)
    for p in changes:
        bad = bytearray(data)
        bad[p] ^= 1
        Path("changed").write_bytes(bad)
        run(ref, "--check", "changed", *options, failure="uncaught exception")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        for name, decl in [("x", "int x = 37;"), ("y", "int y __attribute__((aligned(128)));")]:
            run("gcc", "-fPIC", "-c", "-x", "c", "-", "-o", name+".o", source="__thread "+decl)
            link(ref, Path(name+".so"), ["-shared", "-soname", name+".so", name+".o"])
        objs = ["local.o", "main.o", "general.o", "desc.o"]
        libs = ["x.so", "y.so"]
        for cc, indirect in [("gcc", False), (args.clang, False), ("gcc", True), (args.clang, True)]:
            build(cc, indirect)
            for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("gcc", option, "-pie", "-o", "other", *objs, *libs, "-pthread", "-Wl,-rpath,$ORIGIN")
                exercise(Path("other"), b"")
                run(ref, "--compare-unwind", "other", *ARGS, "-rpath", "$ORIGIN", *objs, *libs)
            for i, mode in enumerate(["lazy", "now"]):
                out = Path(f"{Path(cc).name}-{mode}-{int(indirect)}")
                files = objs+libs if i == 0 else objs[::-1]+libs[::-1]
                flags = ["-z", "pack-relative-relocs"] if i else []
                options = ["-z", mode, "-z", "relro", *flags, "-rpath", "$ORIGIN", *ARGS, *files]
                link(ref, out, options)
                exercise(out, b"")
                inspect(ref, out, options, indirect)
                run(ref, "--check", out, *options[:-2], *files[-2:][::-1], failure="uncaught exception")
        for model, flags in [("ie", ["-fPIE"]), ("gd", ["-fPIC"]),
                             ("desc", ["-fPIC", "-mtls-dialect=gnu2"])]:
            run("gcc", "-O2", *flags, "-x", "c", "-c", "-o", "single.o", "-",
                source="extern __thread int x; int main(void) { return x+5; }")
            out = Path(model)
            options = ["-rpath", "$ORIGIN", *ARGS, "single.o", "x.so"]
            link(ref, out, options)
            run(ref, "--compare-tls", out, *options)
            exercise(out, b"")
            tags = run("readelf", "-Wd", out)
            require(("STATIC_TLS" in tags) == (model == "ie"), "wrong initial-exec flag")
            require(("ld-linux-x86-64.so.2" in tags) == (model == "gd"), "unexpected resolver")
            require(" TLS " not in run("readelf", "-Wl", out), "unnecessary TLS template")
        run(ref, "-o", "invalid", *ARGS, *objs, "x.so", failure="missing executable TLS definition")
        require(not Path("invalid").exists(), "published unresolved TLS import")
    print("Glibc PIEs passed all four TLS models across two DSOs, callbacks and pthreads")


if __name__ == "__main__":
    main()
