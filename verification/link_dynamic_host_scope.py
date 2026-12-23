"""Reconstruct a plugin's global lookup scope from startup DT_NEEDED edges."""

from pathlib import Path

from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_reference_tools import compare_file, require, run, versioned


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


def opens(ref, app, args, *libraries, indirect=False, failure=None):
    """Look up what the Lean linker's own link of `args` leaves to the program that opens it.
    These are the libraries of both."""
    return run(Path(ref).with_name("SystemLinkRunMain"), "opens", *(["--indirect"] if indirect else []), f"--host={app}",
               *(f"--with={p}" for p in libraries), *args, failure=failure)


def startup(ref, tools):
    def lib(name, code, *inputs):
        compile_c("gcc", name+".o", code)
        path = name+".so"
        link(ref, path, ["-rpath", "$ORIGIN", "-shared", "-soname", path, *inputs, name+".o"])
        return path

    leaf = lib("leaf", SUPPLY, versioned("FIRST"))
    wrong = lib("wrong", "int answer=42; long count=1;")
    middle = lib("middle", "int entry(void){return 1;}", leaf)
    nested = lib("nested", "int other(void){return 1;}", wrong)
    direct = executable("direct", leaf)
    needy = executable("versioned", leaf, extra="int answer(long); int call(void){return answer(1);}")
    link(ref, "changed.so", ["-shared", "-soname", leaf, versioned("NEXT"), "leaf.o"])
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
        cases = [(direct, [leaf]), (needy, [leaf]), (indirect, [leaf, middle]), (breadth, [wrong, nested, leaf]),
                 (override, [wrong])]
        for _, tool in tools:
            run(tool, "-o", path, *opts)
            for app, files in cases:
                if tool == ref:
                    compare_file(ref, path, *opts)
                    for order in [files, list(reversed(files))]:
                        opens(ref, app, opts, *order)
                execute(app, env=env)
            path.unlink()
        for app, files, reason in [(indirect, [middle], "dependency"), (direct, [wrong], "dependency"),
                                   (empty, [leaf], "incompatible host"), (bad, [leaf, wrong], "incompatible host"),
                                   (needy, ["changed.so"], "unmet host version"),
                                   (direct, [leaf, leaf], "ambiguous dependency")]:
            opens(ref, app, opts, *files, failure=reason)
        # One snapshot shared by the two closures is loaded once.
        link(ref, path, [*opts, leaf])
        require("NEEDED" in run("readelf", "-Wd", path), "missing dependency")
        opens(ref, indirect, [*opts, leaf], leaf, middle)
        execute(indirect, env=env)
        path.unlink()
