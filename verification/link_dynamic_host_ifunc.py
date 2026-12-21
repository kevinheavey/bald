"""Host data, callbacks and IFUNCs in one plugin under glibc dlopen."""

from pathlib import Path

from link_dynamic import damaged
from link_dynamic_host_scope import SUPPLY, USE, executable
from link_dynamic_objects import compile_c, link
from link_dynamic_scope import execute
from link_dynamic_resolvers import trace
from link_reference_tools import require, run


PLUGIN = """
extern long count;
extern int answer(long);
long *pointer = &count;
static int impl(void) { return answer(count); }
static int bad(void) { return 1; }
static int (*choose(void))(void) { return count ? impl : bad; }
int dispatch(void) __attribute__((ifunc("choose")));
int (*saved)(void) = dispatch;
int test(void) { return saved() == dispatch() ? saved() : 2; }
"""

INDIRECT = """
long count=40;
static int impl(long n){return n+2;}
static int (*choose(void))(long) { return impl; }
int answer(long) __attribute__((ifunc("choose")));
"""


def plugins(ref, tools, clang):
    compile_c("gcc", "supply.o", SUPPLY)
    link(ref, "supply.so", ["-shared", "-soname", "supply.so", "supply.o"])
    app = executable("app", extra=SUPPLY)
    other = executable("other", "supply.so")
    wrong = executable("wrong", extra="long count=40; int answer=42;")
    missing = executable("missing", extra="long count=40;")
    env = {"LD_LIBRARY_PATH": str(Path.cwd())}
    out = Path("use.so")
    flags = ["-shared", "-soname", "use.so", "plugin.o"]
    for local in [False, True]:
        source = PLUGIN.replace("int dispatch(", '__attribute__((visibility("hidden"))) int dispatch(') if local else PLUGIN
        for compiler, call in [("gcc", "-fplt"), (clang, "-fno-plt")]:
            run(compiler, "-O2", "-fPIC", call, "-ffunction-sections", "-fdata-sections", "-x", "c",
                "-c", "-o", "plugin.o", "-", source=source)
            for mode in ["lazy", "now"]:
                args = ["-z", mode, *flags]
                link(ref, out, args)
                run(ref, "--check", out, "--host", app, *args)
                run(ref, "--check", out, "--host", other, *args, "--runtime", "supply.so")
                trace(ref, out, args, failure="missing host relocation snapshot")
                for options in [["--host", app, *args], ["--host", other, *args, "--runtime", "supply.so"]]:
                    results = trace(ref, out, options)
                    require(results and all(v == w for _, _, _, v, w in results), results)
                rows = run("readelf", "-Wr", out)
                require(("IRELATIVE" in rows) == local and "count" in rows and "answer" in rows, rows)
                for host in [app, other]:
                    execute(host, env=env)
                fixed = Path("fixed.so")
                run(ref, "--repair", out, "-o", fixed, "--host", app, *args)
                require(fixed.read_bytes() == out.read_bytes(), "changed plugin bytes")
                fixed.unlink()
                for bad in [missing, wrong]:
                    run(ref, "--repair", out, "-o", fixed, "--host", bad, *args, failure="uncaught exception")
                    require(not fixed.exists(), "invalid repaired plugin")
                damaged(ref, out, ["--host", app, *args], ".rela.dyn", 12, "uncaught exception")
                run(ref, "-o", fixed, "-z", "defs", *args, failure="unresolved import")
                out.unlink()

        # Compare the call paths of independent linkers with a resolver
        # which is independent of the eager relocation schedule.
        compile_c("gcc", "plugin.o", source.replace("count ? impl : bad", "impl"))
        for _, tool in tools:
            run(tool, "-o", out, *flags)
            execute(app, env=env)
            out.unlink()

    # The host itself can supply a resolver to an ordinary plugin.
    resolver = executable("resolver", extra=INDIRECT)
    compile_c("gcc", "plugin.o", USE)
    args = ["--host", resolver, *flags]
    link(ref, out, args)
    rows = trace(ref, out, args)
    require(len(rows) == 1 and rows[0][2] >= 1 << 45, rows)
    execute(resolver, env=env)

    # The host's loader has rebased setting. A file snapshot provides
    # count's initial bytes but cannot supply the live pointer value.
    out.unlink()
    host = executable("runtime-word", extra=SUPPLY+"long *setting = &count;")
    source = "extern long *setting;\n"+PLUGIN.replace("count ? impl", "*setting ? impl")
    compile_c("gcc", "plugin.o", source)
    args = ["--host", host, *flags]
    link(ref, out, args)
    execute(host, env=env)
    trace(ref, out, args, failure="incomplete eager resolver execution")
