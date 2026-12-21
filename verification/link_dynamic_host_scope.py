"""Reconstruct a plugin's global lookup scope from startup DT_NEEDED edges."""

from pathlib import Path

from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_reference_tools import require, run


LOADER = """
#include <dlfcn.h>
int main(void) {
    void *h = dlopen("use.so", RTLD_LAZY);
    if (!h) return 91;
    long **ptr = dlsym(h, "pointer");
    int (*f)(void) = dlsym(h, "test");
    long *global = dlsym(RTLD_DEFAULT, "count");
    if (!f || !ptr || !global || global != *ptr || f() != 42) return 92;
    ++*global;
    int result = f()-1;
    return dlclose(h) ? 93 : result;
}
"""

SUPPLY = "long count=40; int answer(long n){return n+2;}"
USE = """
extern long count;
extern int answer(long);
long *pointer = &count;
int test(void) { return answer(count); }
"""


def executable(name, *libs, extra=""):
    run("gcc", "-O2", "-pie", "-fPIE", "-rdynamic", "-o", name, "-x", "c", "-", "-x", "none",
        "-Wl,--no-as-needed,-rpath,$ORIGIN,-rpath-link,.", *libs, "-ldl", source=LOADER+extra)
    return Path(name)


def startup(ref, tools):
    def lib(name, code, *inputs):
        compile_c("gcc", name+".o", code)
        path = name+".so"
        link(ref, path, ["-rpath", "$ORIGIN", "-shared", "-soname", path, *inputs, name+".o"])
        return path

    leaf = lib("leaf", SUPPLY, "--version", "FIRST")
    wrong = lib("wrong", "int answer=42; long count=1;")
    middle = lib("middle", "int entry(void){return 1;}", leaf)
    nested = lib("nested", "int other(void){return 1;}", wrong)
    direct = executable("direct", leaf)
    versioned = executable("versioned", leaf, extra="int answer(long); int call(void){return answer(1);}")
    link(ref, "changed.so", ["-shared", "-soname", leaf, "--version", "NEXT", "leaf.o"])
    indirect = executable("indirect", middle)
    # A depth-two object with a conflicting type must lose to any
    # depth-one supplier, even when its parent is first on the list.
    breadth = executable("breadth", nested, leaf)
    override = executable("override", wrong, extra=SUPPLY)
    empty = executable("empty")
    bad = executable("bad", wrong, leaf)
    env = {"LD_LIBRARY_PATH": str(Path.cwd())}
    for code, flags in [("plt", []), ("got", ["-fno-plt"])]:
        run("gcc", "-O2", "-fPIC", *flags, "-x", "c", "-c", "-o", "use.o", "-", source=USE)
        path = Path("use.so")
        opts = ["-shared", "-soname", "use.so", "use.o"]
        cases = [(direct, [leaf]), (versioned, [leaf]), (indirect, [leaf, middle]), (breadth, [wrong, nested, leaf]),
                 (override, [wrong])]
        for _, tool in tools:
            run(tool, "-o", path, *opts)
            for app, files in cases:
                if tool == ref:
                    for order in [files, list(reversed(files))]:
                        run(ref, "--check", path, "--host", app, *opts, "--runtime", *order)
                execute(app, env=env)
            path.unlink()
        args = ["--host", indirect, *opts, "--runtime", leaf, middle]
        link(ref, path, args)
        require("NEEDED" not in run("readelf", "-Wd", path), "host leaked into dependencies")
        run(ref, "--repair", path, "-o", code+".fixed", *args)
        require(path.read_bytes() == Path(code+".fixed").read_bytes(), "changed plugin repair")
        for app, files, reason in [(indirect, [middle], "dependency"), (direct, [wrong], "dependency"),
                                   (empty, [leaf], "incompatible host"), (bad, [leaf, wrong], "incompatible host"),
                                   (versioned, ["changed.so"], "unmet host version"),
                                   (direct, [leaf, leaf], "ambiguous dependency")]:
            run(ref, "--check", path, "--host", app, *opts, "--runtime", *files, failure=reason)
        path.unlink()
        # One snapshot shared by the two closures is loaded once.
        link(ref, path, ["--host", indirect, *opts, leaf, "--runtime", middle])
        execute(indirect, env=env)
        path.unlink()
