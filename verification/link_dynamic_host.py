"""Load shared objects whose required data and function come from a PIE."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from link_dynamic import damaged
from link_dynamic_code import build
from link_dynamic_host_scope import startup
from link_dynamic_host_ifunc import plugins
from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_libc import INTERP
from link_reference_tools import assemble, require, run


LOADER = """
#include <dlfcn.h>
long count = 40;
int main(void) {
    void *h = dlopen("use.so", RTLD_LAZY);
    if (!h) return 91;
    long **p = dlsym(h, "pointer");
    int (*f)(void) = dlsym(h, "test");
    if (!p || *p != &count || !f || f() != 42) return 92;
    ++count;
    int result = f()-1;
    return dlclose(h) ? 93 : result;
}
"""

HOST = LOADER + "int answer(long n) { return n+2; }"

USE = """
extern long count;
extern int answer(long);
long *pointer = &count;
int test(void) { return answer(count); }
"""

PIE = ["-pie", "--dynamic-linker", INTERP, "--glibc"]
PLUGIN = ["-shared", "-soname", "use.so"]


def host(ref, tool, d, opts):
    out = d/"app"
    if tool == ref:
        link(ref, out, [*opts, *PIE, "exe.o"])
    else:
        (d/"ld").symlink_to(Path(shutil.which(tool)).resolve())
        run("gcc", "-B"+str(d.resolve())+"/", "-rdynamic", "-pie", "exe.o", "-ldl", "-o", out)
    return out.resolve()


def interposed(ref, app, wrong):
    # The host can supply an optional callback or override a definition
    # in a DT_NEEDED library. Both paths must reject a data symbol.
    weak = """
    extern long count;
    extern int answer(long) __attribute__((weak));
    long *pointer = &count;
    int test(void) { return answer ? answer(count) : count+2; }
    """
    for name, flag in [("weak", "-fplt"), ("indirect", "-fno-plt")]:
        run("gcc", "-O2", "-fPIC", flag, "-x", "c", "-c", "-o", name+".o", "-", source=weak)
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "fallback.o", "-", source=LOADER)
    fallback = Path("fallback")
    link(ref, fallback, ["-E", *PIE, "fallback.o"])
    compile_c("gcc", "provider.o", "long count=0; int answer(long n) { return -1; }")
    link(ref, "provider.so", ["-shared", "-soname", "provider.so", "provider.o"])
    for label, inputs in [("weak", ["weak.o"]), ("indirect", ["indirect.o"]), ("override", ["use.o", "provider.so"])]:
        folder = Path(label)
        folder.mkdir()
        path = folder/"use.so"
        args = [*PLUGIN, *inputs]
        link(ref, path, ["--host", app, *args])
        run(ref, "--check", path, *args)
        run(ref, "--check", path, "--host", wrong, *args, failure="incompatible host")
        env = {"LD_LIBRARY_PATH": f"{folder.resolve()}:{Path.cwd()}"}
        execute(app, env=env)
        if label != "override":
            run(ref, "--check", path, "--host", fallback, *args)
            execute(fallback, env=env)


def reject(ref, app):
    args = [*PLUGIN, "use.o"]
    for strict in [["-z", "defs"], ["--no-undefined"], ["-z", "undefs", "-z", "defs"]]:
        run(ref, "-o", "absent", *args, *strict, failure="unresolved import")
        require(not Path("absent").exists(), "failed strict link published output")
    for label, code in [
            ("absent", "long count=40;"),
            ("wrong", "long count=40; int answer=42;"),
            ("hidden", 'long count=40; __attribute__((visibility("hidden"))) int answer(long n){return n;}')]:
        run("gcc", "-O2", "-x", "c", "-fPIE", "-c", "-o", label+".o", "-",
            source=code+" int main(void){return 0;}")
        link(ref, label, ["-E", *PIE, label+".o"])
        run(ref, "--check", "use.so", "--host", label, *args, failure="incompatible host")
        run(ref, "--repair", "use.so", "-o", "failed", "--host", label, *args, failure="incompatible host")
        require(not Path("failed").exists(), "failed host check published a repair")
    interposed(ref, app, "wrong")
    # Explicit versions still require a named link-time provider, and a
    # PIE cannot defer a strong reference to an unspecified future host.
    assemble("version", ".data\n.globl ref\nref: .quad old\n.symver old,answer@OLD")
    run(ref, "-o", "invalid", *PLUGIN, "version.o", failure="unresolved import")
    run(ref, "-o", "invalid", "-pie", "--dynamic-linker", INTERP, "-z", "undefs",
        assemble("entry", ".globl _start\n_start: call answer@PLT"), failure="unresolved import")
    for section, delta in [(".dynsym", 28), (".rela.dyn", 16), (".rela.plt", 12), (".text", 0)]:
        damaged(ref, "use.so", ["--host", app, *args], section, delta, "uncaught exception")


def collected(ref, tools, hosts):
    # A strong reference in a dead section creates no obligation, even
    # for --host. The surviving object and callback are still required.
    source = """
    extern long count;
    extern int answer(long);
    extern int absent;
    static int *dead __attribute__((used)) = &absent;
    long *pointer = &count;
    int (*callback)(long) = &answer;
    """
    run("gcc", "-O2", "-fdata-sections", "-fPIC", "-x", "c", "-c", "-o", "data.o", "-", source=source)
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "loader.o", "-", source="""
    #include <dlfcn.h>
    long count = 40;
    int answer(long n) { return n+2; }
    int main(void) {
        void *h = dlopen("use.so", RTLD_NOW);
        if (!h) return 91;
        long **p = dlsym(h, "pointer");
        int (**cb)(long) = dlsym(h, "callback");
        if (!p || *p != &count || !cb || !*cb) return 92;
        int result = (*cb)(**p);
        return dlclose(h) ? 93 : result;
    }
    """)
    loader = Path("loader")
    link(ref, loader, ["-E", *PIE, "loader.o"])
    args = ["--gc-sections", *PLUGIN, "data.o"]
    for _, tool in tools:
        path = Path("use.so")
        build(tool, ref, path, args)
        rows = run("readelf", "-Wr", path)
        require(all(n in rows for n in ["count", "answer"]) and "absent" not in rows, rows)
        if tool == ref:
            for app in [loader, *hosts]:
                run(ref, "--check", path, "--host", app, *args)
            run(ref, "--repair", path, "-o", "fixed.so", "--host", loader, *args)
            require(Path("fixed.so").read_bytes() == path.read_bytes(), "collected host repair")
        execute(loader, env={"LD_LIBRARY_PATH": str(Path.cwd())})
        path.unlink()
    run(ref, "-o", "bad", "-z", "defs", *args, failure="unresolved import")
    run(ref, "-o", "bad", "--host", loader, *args, "--no-gc-sections", failure="incompatible host")
    require(not Path("bad").exists(), "invalid host link published output")

    # Removing the final host reference must leave a checkable plugin.
    compile_c("gcc", "dead.o", "extern int absent; static int *dead __attribute__((used))=&absent; long kept=42;")
    args = ["--gc-sections", *PLUGIN, "dead.o"]
    link(ref, "plain.so", args)
    link(ref, "bound.so", ["--host", loader, *args])
    run(ref, "--repair", "plain.so", "-o", "repaired.so", "--host", loader, *args)
    require(Path("bound.so").read_bytes() == Path("plain.so").read_bytes() == Path("repaired.so").read_bytes(),
            "host changed a plugin with no live imports")
    run(ref, "--check", "plain.so", "--host", "plain.so", *args, failure="expected a dynamic host executable")


def test(ref, tools):
    run("gcc", "-O2", "-fPIE", "-x", "c", "-c", "-o", "exe.o", "-", source=HOST)
    hosts = []
    for tag, tool in tools:
        d = Path(tag)
        d.mkdir()
        hosts.append(host(ref, tool, d, ["--export-dynamic"]))
    collected(ref, tools, hosts)
    # The original minimal data-only plugin, without any link-time DSO.
    run("gcc", "-O2", "-fPIC", "-x", "c", "-c", "-o", "ptr.o", "-",
        source="extern long count; long *pointer = &count;")
    link(ref, "ptr.so", [*PLUGIN, "ptr.o"])
    for app in hosts:
        run(ref, "--check", "ptr.so", *PLUGIN, "ptr.o", "--host", app)
    for kind, flags in [("plt", []), ("got", ["-fno-plt"])]:
        run("gcc", "-O2", "-fPIC", *flags, "-x", "c", "-c", "-o", "use.o", "-", source=USE)
        for tag, tool in tools:
            for mode in ["lazy", "now"]:
                path = Path("use.so")
                args = ["-z", mode, *PLUGIN, "use.o"]
                build(tool, ref, path, args)
                rows = run("readelf", "-Wr", path)
                require("count" in rows and "answer" in rows and
                        ("JUMP_SLOT" in rows) == (kind == "plt"), rows)
                require("NEEDED" not in run("readelf", "-Wd", path), "spurious DT_NEEDED")
                for app in hosts:
                    if tool == ref:
                        run(ref, "--check", path, "--host", app, *args)
                    execute(app, env={"LD_LIBRARY_PATH": str(Path.cwd())})
                if tool == ref:
                    other = Path(f"bound-{kind}-{mode}.so")
                    link(ref, other, ["-z", "defs", "-z", "undefs", "--host", hosts[0], *args])
                    require(other.read_bytes() == path.read_bytes(), "host changed plugin bytes")
                    if kind == "plt" and mode == "lazy":
                        reject(ref, hosts[0])
                path.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("bfd", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools)
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        startup(ref, tools)
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        plugins(ref, tools, args.clang)
    print("Lean checked host imports, startup dependencies, IFUNCs, preemption, collection, PLT and GOT callbacks and strict links")


if __name__ == "__main__":
    main()
