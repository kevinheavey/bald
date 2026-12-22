"""Run the exact ld commands of gcc and clang against the installed libraries.

The arguments come from the driver's own `-###` output. Each program is
linked by the reference, GNU ld, LLD and Bald, and all four must behave alike.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import tempfile

from link_reference_bsd import library
from link_reference_tools import require, run

SORT = r"""
#include <errno.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int compare(const void *, const void *);
double area(double);
void *work(void *);
extern double (*volatile root)(double);
int main(int argc, char **argv) {
    int row[] = {5, 3, 9, 1};
    qsort(row, 4, sizeof *row, compare);
    pthread_t threads[4];
    long sum = 0;
    for (long i = 0; i < 4; i++) if (pthread_create(&threads[i], 0, work, (void *)i)) return 2;
    for (int i = 0; i < 4; i++) {
        void *result;
        if (pthread_join(threads[i], &result)) return 3;
        sum += (long)result;
    }
    FILE *self = fopen(argv[0], "rb");
    char magic[4] = {0};
    if (!self || fread(magic, 1, 4, self) != 4 || memcmp(magic, "\177ELF", 4)) return 4;
    fclose(self);
    errno = 0;
    if (fopen("/nonexistent/file", "r") || errno != ENOENT) return 5;
    fprintf(stdout, "%d %d %d %d %.3f %ld %d\n", row[0], row[1], row[2], row[3],
            area(argc + 1.0), sum, root == sqrt);
    fputs("done\n", stderr);
    return 7;
}
"""
WORK = r"""
#include <math.h>
#include <pthread.h>
#include <stdlib.h>
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static long total;
static _Thread_local long mine = 3;
int compare(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
double (*volatile root)(double) = sqrt;
double area(double r) { return 3.25 * pow(r, 2) + root(r) + sin(r); }
void *work(void *p) {
    mine += (long)p * 10;
    for (int i = 0; i < 1000; i++) {
        pthread_mutex_lock(&lock);
        total++;
        pthread_mutex_unlock(&lock);
    }
    free(malloc(100));
    return (void *)mine;
}
"""

# Shared library source, then clients of it.
PROVIDER = r"""
#include <stdio.h>
int table[4] = {1, 2, 3, 4};
extern int alias[4] __attribute__((weak, alias("table")));
__thread int counter = 40;
int twice(int n) { return 2*n; }
int (*address(void))(int) { return twice; }
int hook(void) { return 1; }
int ask(void) { return hook(); }
int second(void) { return alias[1]; }
int bump(void) { return ++counter; }
__attribute__((constructor)) static void up(void) { puts("library up"); }
__attribute__((destructor)) static void down(void) { puts("library down"); }
"""
CLIENT = r"""
#include <stdio.h>
extern int table[4], alias[4];
extern __thread int counter;
int twice(int), ask(void), second(void), bump(void), (*address(void))(int);
int hook(void) { return 9; }
int (*const kept)(int) = twice;
int main(void) {
    table[1] = 77;
    counter++;
    printf("%d %d %d %d %d %d %d\n", twice(4), kept == address(), address() == twice,
           alias[1], second(), ask(), bump());
    return counter;
}
"""
START = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int common[100]; char wide[64] __attribute__((aligned(4096))) = "wide";
extern int common2;
extern void missing(void) __attribute__((weak));
#define ENTRY(n) __attribute__((section("registry"), used)) static int entry##n = n
ENTRY(1); ENTRY(2); ENTRY(4);
extern int __start_registry[], __stop_registry[];
__attribute__((constructor(200))) static void b(void) { puts("b"); }
__attribute__((constructor(101))) static void a(void) { puts("a"); }
__attribute__((constructor)) static void c(void) { puts("c"); }
__attribute__((destructor)) static void z(void) { puts("z"); }
__attribute__((section(".preinit_array"), used)) static void (*early)(void) = a;
static void last(void) { puts("last"); }
static int chosen(void) { return 21; }
static int (*pick(void))(void) { return chosen; }
static int which(void) __attribute__((ifunc("pick")));
int (*volatile pointer)(void) = which;
__asm__(".pushsection \"odd name-1\",\"a\"\nodd: .asciz \"odd\"\n.popsection");
extern const char odd[] __attribute__((visibility("hidden")));
__thread char pad = 'p'; __thread long aligned __attribute__((aligned(64))) = 5; __thread int zero[9];
int main(void) {
    atexit(last);
    int sum = 0;
    for (int *p = __start_registry; p < __stop_registry; p++) sum += *p;
    printf("%d %d %s %d %d %d %s %c %ld %d %d\n", sum, common[99], wide, (int)((long)wide % 4096),
           missing == 0, which() + pointer(), odd, pad, aligned, zero[8], (int)((long)&aligned % 64));
    return 0;
}
"""
# LLD does not turn .ctors into .init_array.
OLD = r"""
#include <stdio.h>
typedef void (*callback)(void);
static void one(void) { puts("one"); }
static void two(void) { puts("two"); }
static void three(void) { puts("three"); }
__attribute__((section(".ctors"), used)) static callback old[] = {two, one};
__attribute__((section(".ctors.65000"), used)) static callback first[] = {three};
int main(void) { puts("main"); return 0; }
"""
JUMPS = r"""
#include <math.h>
#include <stdio.h>
#include <string.h>
int pick(int n) {
    switch (n) { case 0: return 11; case 1: return 5; case 2: return 7; case 3: return 90;
                 case 4: return 2; case 5: return 33; default: return 0; }
}
const char *names[] = {"zero", "one", "same tail", "tail"};
size_t (*const measure)(const char *) = strlen;
int main(int argc, char **argv) {
    long double x = sqrtl(argc + 1.0L);
    int sum = 0;
    for (int i = 0; i < 9; i++) sum += pick(i);
    printf("%d %s %zu %.4Lf %s\n", sum, names[argc], measure(names[2]), x, strchr("a,tail", ','));
    return 0;
}
"""
UNUSED = r"""
int undefined_anywhere(void);
int dead(void) { return undefined_anywhere(); }
int live(void) { return 6; }
"""
USES = '#include <stdio.h>\nint live(void); int main(void) { printf("%d\\n", live()); return 0; }\n'
CXX = r"""
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>
struct Base { virtual ~Base() {} virtual int value() const = 0; };
struct Derived : Base { int value() const override { return 7; } };
thread_local std::string local = "tls";
int main() {
    std::map<std::string, int> m{{"a", 1}, {"b", 2}};
    try { std::vector<int> v(3); v.at(9); }
    catch (std::out_of_range &) { std::cout << "caught " << m["a"] + m["b"] << "\n"; }
    std::thread([] { local += "x"; try { throw 5; } catch (int i) { std::cout << local << i << std::endl; } }).join();
    Base *b = new Derived;
    std::cout << b->value() << dynamic_cast<Derived *>(b)->value() << typeid(*b).name() << "\n";
    delete b;
}
"""
PLUGIN = r"""
#include <stdio.h>
static __thread int local = 2;
__thread int shared = 5;
int number = 30;
static int *const pointer = &number;
int call(int n) { local += n; shared += local; printf("plugin %d %d\n", local, shared); return *pointer + shared; }
"""
LOADER = r"""
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { puts(dlerror()); return 1; }
    int (*call)(int) = (int (*)(int))dlsym(h, "call");
    printf("%d %d\n", call(1), call(2));
    return dlclose(h);
}
"""


class Bench:
    def __init__(self, reference, bald):
        self.linkers = {"reference": reference, "gnu": shutil.which("ld.bfd") or shutil.which("ld"),
                        "bald": bald}
        lld = shutil.which("ld.lld") or shutil.which("ld.lld-22") or shutil.which("ld.lld-18")
        require(all(self.linkers.values()) and lld, ("missing linker", self.linkers, lld))
        self.linkers["lld"] = lld

    def argv(self, *driver):
        """The arguments the compiler driver would pass to its linker."""
        p = subprocess.run([*driver, "-###"], text=True, capture_output=True)
        require(p.returncode == 0, (driver, p.stderr))
        # GCC escapes characters such as $ and ? even inside its quotes.
        rows = [shlex.split(re.sub(r'\\([^\\"])', r"\1", row)) for row in p.stderr.splitlines() if row.startswith((" ", '"', "/"))]
        rows = [row for row in rows if row and re.fullmatch(r"(.*/)?(collect2|ld(\.\w+)?)", row[0])]
        require(len(rows) == 1, (driver, p.stderr))
        return rows[0][1:]

    def link(self, who, out, *driver, failure=None):
        argv = self.argv(*driver, "-o", str(out))
        return run(self.linkers[who], *argv, failure=failure)


def compile_all(cc, sources, flags, where):
    objects = []
    for i, code in enumerate(sources):
        suffix = "cc" if "++" in cc else "c"
        src, obj = where/f"s{i}.{suffix}", where/f"s{i}.o"
        src.write_text(code)
        run(cc, *flags, "-c", str(src), "-o", str(obj))
        objects.append(str(obj))
    return objects


def observe(path, *args, env=()):
    # argv[0] differs between the linkers, so programs do not print it.
    p = subprocess.run([path, *args], capture_output=True, timeout=20, env={**os.environ, **dict(env)})
    return p.returncode, p.stdout, p.stderr


def compare(bench, where, make, args=(), envs=({},), skip=()):
    """Link with every linker and require the same behavior in each environment."""
    seen = {}
    for who in bench.linkers:
        if who not in skip:
            out = where/f"{who}.out"
            make(who, out)
            seen[who] = [observe(out, *args, env=e) for e in envs]
    require(seen["reference"][0][0] >= 0, seen["reference"])
    require(all(v == seen["reference"] for v in seen.values()), seen)
    return where/"reference.out"


def programs(clang):
    """name, compiler, sources, compile flags, link flags, environments"""
    now, never = {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}
    finish = [SORT, WORK]
    for cc in ("gcc", clang):
        tag = "clang" if cc == clang else cc
        for pie, compile_pie, link_pie in (("pie", "-fPIE", "-pie"), ("no-pie", "-fno-pie", "-no-pie")):
            for level in ("-O0", "-O2"):
                yield f"stdio-{tag}-{pie}{level}", cc, finish, [compile_pie, level], [link_pie, "-lm", "-pthread"], [{}]
        yield f"jumps-{tag}", cc, [JUMPS], ["-O2"], ["-lm"], [{}]
    both = [("pie", ["-fPIE"], ["-pie"]), ("no-pie", ["-fno-pie"], ["-no-pie"])]
    for tag, c, l in both:
        yield f"start-{tag}", "gcc", [START], ["-fcommon", *c], l, [{}]
        yield f"lazy-{tag}", "gcc", finish, ["-O2", *c], [*l, "-Wl,-z,lazy", "-lm"], [{}, now, never]
        yield f"noplt-{tag}", "gcc", finish, ["-O2", "-fno-plt", *c], [*l, "-lm"], [{}]
        yield f"pic-{tag}", "gcc", finish, ["-O2", "-fPIC"], [*l, "-lm"], [{}]
        yield f"gc-{tag}", "gcc", [USES, UNUSED], ["-ffunction-sections", "-fdata-sections", *c], \
            [*l, "-Wl,--gc-sections"], [{}]
        yield f"cxx-{tag}", "g++", [CXX], c, l, [{}]
        yield f"cxx-O2-{tag}", "g++", [CXX], ["-O2", *c], l, [{}]
    # The startup code in rcrt1.o or crt1.o and libc.a relocates the program.
    for tag, pie, static in (("static-pie", "-fPIE", "-static-pie"), ("static", "-fno-pie", "-static")):
        for cc in ("gcc", clang):
            yield f"{tag}-stdio-{'clang' if cc == clang else cc}", cc, finish, [pie, "-O2"], \
                [static, "-lm", "-pthread"], [{}]
        yield f"{tag}-start", "gcc", [START], ["-fcommon", pie], [static], [{}]
        yield f"{tag}-jumps", "gcc", [JUMPS], ["-O2", pie, "-fno-plt"], [static, "-lm"], [{}]
        yield f"{tag}-relr", "gcc", finish, ["-O2", pie], [static, "-Wl,-z,pack-relative-relocs", "-lm"], [{}]
        yield f"{tag}-now", "gcc", finish, ["-O2", pie], [static, "-Wl,-z,now", "-lm"], [{}]
        yield f"{tag}-gc", "gcc", [USES, UNUSED], ["-ffunction-sections", pie], [static, "-Wl,--gc-sections"], [{}]
        yield f"{tag}-cxx", "g++", [CXX], ["-O2", pie], [static], [{}]
        for model in ("-ftls-model=global-dynamic", "-ftls-model=local-dynamic", "-mtls-dialect=gnu2"):
            yield f"{tag}{model}", "gcc", [START], ["-fcommon", "-fPIC", "-O2", model], [static], [{}]
    yield "alignment", "gcc", [START.replace("aligned(4096)", "aligned(65536)")], ["-fcommon"], [], [{}]
    yield "pages", "gcc", finish, ["-O2"], ["-Wl,-z,max-page-size=65536", "-lm"], [{}]
    yield "ctors", "gcc", [OLD], [], [], [{}]
    yield "relr", "gcc", finish, ["-O2"], ["-Wl,-z,pack-relative-relocs", "-lm"], [{}]
    yield "sysv", "gcc", finish, ["-O2"], ["-Wl,--hash-style=sysv", "-lm"], [{}]
    yield "options", "gcc", finish, ["-O2", "-g"], ["-s", "-Wl,-O1,--sort-common,-z,relro,-z,now,-z,noexecstack",
          "-Wl,--as-needed", "-lm", "-ldl"], [{}]


def libraries(bench, where):
    provider = compile_all("gcc", [PROVIDER], ["-fPIC", "-O2"], where)
    for tag, flags in (("pie", ["-fPIE", "-pie"]), ("no-pie", ["-fno-pie", "-no-pie"]), ("pic", ["-fPIC", "-pie"])):
        for model in ("", "-ftls-model=global-dynamic"):
            if model and tag != "pic":
                continue
            here = where/(tag+model)
            here.mkdir()
            client = compile_all("gcc", [CLIENT], ["-O2", flags[0], *filter(None, [model])], here)

            def make(who, out):
                libs = here/who
                libs.mkdir()
                bench.link(who, libs/"libprovider.so", "gcc", "-shared", "-Wl,-soname,libprovider.so.1", *provider)
                (libs/"libprovider.so.1").symlink_to("libprovider.so")
                bench.link(who, out, "gcc", flags[1], *client, f"-L{libs}", "-lprovider", f"-Wl,-rpath,{libs}")

            compare(bench, here, make, envs=({}, {"LD_BIND_NOW": "1"}))
    # Mixed producers: the reference library serves every linker's program.
    here = where/"mixed"
    here.mkdir()
    client = compile_all("gcc", [CLIENT], ["-fno-pie"], here)
    lib = where/"pie"/"reference"
    compare(bench, here, lambda who, out: bench.link(
        who, out, "gcc", "-no-pie", *client, f"-L{lib}", "-lprovider", f"-Wl,-rpath,{lib}"))


def plugins(bench, where):
    host = where/"host"
    source = where/"host.c"
    source.write_text(LOADER)
    run("gcc", str(source), "-o", str(host))
    for flags in (["-O2"], ["-O2", "-mtls-dialect=gnu2"], ["-O0"]):
        here = where/"".join(flags)
        here.mkdir()
        objects = compile_all("gcc", [PLUGIN], ["-fPIC", *flags], here)
        seen = {}
        for who in bench.linkers:
            lib = here/f"{who}.so"
            bench.link(who, lib, "gcc", "-shared", *objects)
            seen[who] = observe(host, str(lib))
        require(seen["reference"][0] == 0 and all(v == seen["reference"] for v in seen.values()), seen)


def searches(bench, where):
    """-L order, linker scripts, archives and as-needed libraries."""
    objects = compile_all("gcc", [USES], [], where)
    for name, value in (("first", 6), ("second", 8)):
        d = where/name
        d.mkdir()
        obj = compile_all("gcc", [f"int live(void) {{return {value};}}"], ["-fPIC"], d)
        run("ar", "rcs", str(d/"libreal.a"), *obj)
    first, second = where/"first", where/"second"
    (first/"liblive.so").write_text(
        "/* GNU ld script */ OUTPUT_FORMAT(elf64-x86-64)\nGROUP ( libreal.a AS_NEEDED ( -lm libm.so.6 ) )\n")
    run("ar", "rcsT", str(second/"liblive.a"), str(second/"s0.o"))
    for tag, order, expected in (("script", (first, second), b"6\n"), ("archive", (second, first), b"8\n")):
        here = where/tag
        here.mkdir()
        out = compare(bench, here, lambda who, out: bench.link(
            who, out, "gcc", *objects, *(f"-L{d}" for d in order), "-llive"), skip=("lld",) if tag == "script" else ())
        require(observe(out)[1] == expected, tag)
        needed = re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(out)))
        require(needed == ["libc.so.6"], needed)


def bsd(bench, where):
    """Archives with inline names, as made by the ar of BSD systems. GNU ld
    does not read their symbol index."""
    objects = compile_all("gcc", [USES, "int live(void) {return 5;}"], [], where)
    for width in (4, 8):
        here = where/str(width)
        here.mkdir()
        (here/"liblive.a").write_bytes(library([(objects[1], "live")], width))
        out = compare(bench, here, lambda who, out: bench.link(who, out, "gcc", objects[0], f"-L{here}", "-llive"), skip=("gnu",))
        require(observe(out)[1] == b"5\n", width)


def names(bench, where):
    """Names on the command line and in objects are the same bytes."""
    lib = compile_all("gcc", ["int na\u00efve(void) { return 5; }"], ["-fPIC"], where)
    here = where/"client"
    here.mkdir()
    client = compile_all("gcc", ["int na\u00efve(void); int main(void) { return na\u00efve(); }"], [], here)
    soname = "lib\u00e9t\u00e9.so"

    def make(who, out):
        d = where/f"{who}-\u00fc"
        d.mkdir()
        bench.link(who, d/soname, "gcc", "-shared", f"-Wl,-soname,{soname}", "-Wl,-init,na\u00efve", *lib)
        bench.link(who, out, "gcc", *client, str(d/soname), f"-Wl,-rpath,{d}")
        require("(INIT)" in run("readelf", "-dW", str(d/soname)), who)

    require(observe(compare(bench, where, make))[0] == 5, "wrong status")


def refusals(bench, where):
    out = where/"out"
    good = compile_all("gcc", [USES, "int live(void){return 1;}"], [], where)

    def refuse(text, *driver):
        out.write_bytes(b"previous")
        bench.link("reference", out, *driver, failure=text)
        require(out.read_bytes() == b"previous", "a failed link changed its output")

    refuse("undefined reference to `live'", "gcc", good[0])
    for i, (code, flags, text) in enumerate((
        ("int live(void){return 2;}", [], "multiple definition of `live'"),
        ("int puts(const char *); __asm__(\".pushsection .rodata\\n.quad puts\\n.popsection\");", [], "recompile with -fPIC"),
        ('__attribute__((section(".got"))) int x = 1;', [], "reserved"),
        ("int x; int *f(void){return &x;}", ["-fno-pie"], "recompile with -fPI"),
        ("int g(void){return 1;}", ["-flto"], "LTO"),
        ("int g(void){return 1;}", ["-m32"], "ELF"),
    )):
        d = where/str(i)
        d.mkdir()
        extra = compile_all("gcc", [code], flags, d)
        refuse(text, "gcc", *good, *extra)
    # The program is checked for the library's own references too.
    open_ = compile_all("gcc", ["int absent(void); int f(void){return absent();}"], ["-fPIC"], where/"0")
    bench.link("reference", where/"libopen.so", "gcc", "-shared", *open_)
    late = ["gcc", *good, "-Wl,--no-as-needed", str(where/"libopen.so")]
    refuse("undefined reference to `absent'", *late)
    bench.link("reference", out, *late, "-Wl,--allow-shlib-undefined")
    out.unlink()
    refuse("-lnowhere", "gcc", *good, "-lnowhere")
    refuse("--no-such-option", "gcc", *good, "-Wl,--no-such-option")
    refuse("-static conflicts with --dynamic-linker", "gcc", "-static", "-Wl,--dynamic-linker=/lib/ld.so", *good)
    for static in ("-static", "-static-pie"):
        refuse("shared library in a static", "gcc", static, *good, str(where/"libopen.so"))
    # The code around a TLS descriptor has to be one of the known forms.
    odd = where/"odd"
    odd.mkdir()
    code = "__thread int t; __asm__(\".text\\n.globl odd\\nodd: movq t@tlsdesc(%rip), %rax\\nret\");"
    refuse("unrecognized TLS instruction sequence", "gcc", "-static-pie", *good, *compile_all("gcc", [code], ["-fPIC"], odd))
    (where/"libbad.so").write_text("SECTIONS { }")
    refuse("SECTIONS", "gcc", *good, f"-L{where}", "-lbad")
    # Damaged objects may be refused or linked, but never crash the linker.
    data = Path(good[1]).read_bytes()
    broken = where/"broken.o"
    argv = bench.argv("gcc", good[0], str(broken), "-o", str(out))
    step = max(1, len(data)//60)
    for i in range(0, len(data), step):
        for b in (data[:i], data[:i]+b"\xff"*8+data[i+8:]):
            broken.write_bytes(b)
            p = subprocess.run([bench.linkers["reference"], *argv], text=True, capture_output=True, timeout=30)
            require(p.returncode in (0, 1) and (p.returncode == 0 or p.stderr.startswith("link-reference:")), (i, p))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--only", help="run the cases whose name contains this text")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    options = parser.parse_args()
    bench = Bench(options.reference.resolve(), options.bald.resolve())
    cases = {f.__name__: f for f in (libraries, plugins, searches, bsd, names, refusals)}
    for name, cc, sources, flags, ld, envs in programs(options.clang):
        def program(bench, where, cc=cc, sources=sources, flags=flags, ld=ld, envs=envs):
            objects = compile_all(cc, sources, flags, where)
            compare(bench, where, lambda who, out: bench.link(who, out, cc, *objects, *ld), envs=envs,
                    skip=("lld",) if sources == [OLD] else ())
        cases[name] = program
    if options.only:
        cases = {k: v for k, v in cases.items() if options.only in k}
    require(cases, "no matching case")

    with tempfile.TemporaryDirectory(prefix="system-link-") as root:
        def one(name):
            where = Path(root)/name
            where.mkdir()
            try:
                cases[name](bench, where)
            except Exception as e:  # noqa: BLE001 - report every failing case
                return f"{name}: {type(e).__name__}: {e}"
            return None
        with ThreadPoolExecutor(options.jobs) as pool:
            failed = [r for r in pool.map(one, cases) if r]
    for r in failed:
        print(r)
    require(not failed, f"{len(failed)} of {len(cases)} cases failed")
    print(f"{len(cases)} system link cases passed")


if __name__ == "__main__":
    main()
