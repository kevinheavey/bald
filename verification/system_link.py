"""Run the exact ld commands of gcc and clang against the installed libraries.

The arguments come from the driver's own `-###` output. Each program is
linked by the reference, GNU ld, LLD and Bald, and all four must behave alike.
"""

import argparse
import itertools
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from link_reference_bsd import library
from link_reference_tools import driver_arguments, require, run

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
    # The command that runs a program for another machine.
    runner = ()

    def __init__(self, reference, bald):
        self.linkers = {"reference": reference, "gnu": shutil.which("ld.bfd") or shutil.which("ld"),
                        "bald": bald}
        lld = shutil.which("ld.lld") or shutil.which("ld.lld-22") or shutil.which("ld.lld-18")
        require(all(self.linkers.values()) and lld, ("missing linker", self.linkers, lld))
        self.linkers["lld"] = lld
        version = re.search(r"LLD (\d+)", run(lld, "--version"))
        # Older ones differ, for example without -z nodynamic-undefined-weak. check-relr-proof.sh puts the right one first.
        require(version and int(version[1]) >= 23, f"{lld} is too old: put the folder that scripts/reference_lld.py prints in front of PATH")

    def argv(self, *driver):
        return driver_arguments(*driver)

    def link(self, who, out, *driver, failure=None):
        argv = self.argv(*driver, "-o", str(out))
        # The largest link takes the Lean linker 20 s of CPU time, and CI runs several at once.
        return run(self.linkers[who], *argv, failure=failure, timeout=180)


def compile_all(cc, sources, flags, where):
    objects = []
    for i, code in enumerate(sources):
        suffix = "cc" if "++" in cc else "c"
        src, obj = where/f"s{i}.{suffix}", where/f"s{i}.o"
        src.write_text(code)
        run(cc, *flags, "-c", str(src), "-o", str(obj))
        objects.append(str(obj))
    return objects


def observe(path, *args, env=(), runner=()):
    # argv[0] differs between the linkers, so programs do not print it.
    p = subprocess.run([*runner, path, *args], capture_output=True, timeout=60 if runner else 20, env={**os.environ, **dict(env)})
    return p.returncode, p.stdout, p.stderr


def compare(bench, where, make, args=(), envs=({},), skip=()):
    """Link with every linker and require the same behavior in each environment."""
    seen = {}
    for who in bench.linkers:
        if who not in skip:
            out = where/f"{who}.out"
            make(who, out)
            seen[who] = [observe(out, *args, env=e, runner=bench.runner) for e in envs]
    require(seen["reference"][0][0] >= 0, seen["reference"])
    require(all(v == seen["reference"] for v in seen.values()), seen)
    return where/"reference.out"


# Local dynamic access names the whole block of thread-local storage.
MODULE = r"""
#include <pthread.h>
#include <stdio.h>
static __thread int count = 3, table[5] = {1, 2};
static __thread long total;
__attribute__((noinline)) int step(int n) {
    count += n; table[1] += count; total += table[1];
    return count + table[1] + total;
}
static void *thread(void *p) { printf("%d\n", step(4)); return p; }
int main(void) {
    pthread_t t;
    printf("%d\n", step(1));
    pthread_create(&t, 0, thread, 0);
    pthread_join(t, 0);
    printf("%d\n", step(2));
}
"""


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
    for dialect in ("gnu", "gnu2"):
        for kind in ("-pie", "-no-pie", "-static", "-static-pie"):
            yield f"module-{dialect}{kind}", "gcc", [MODULE], \
                ["-O2", "-fPIC", "-ftls-model=local-dynamic", "-mtls-dialect="+dialect], [kind, "-pthread"], [{}]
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


def orders(bench, where):
    """Every order of an object, two archives and a library, searched as
    GNU ld does and as LLD does."""
    sources = {
        "main": "int x(void), z(void); __attribute__((weak)) int w(void);"
                "void _start(void) {long n = x()+4*z()+16*(w ? w() : 0);"
                "__asm__ volatile (\"syscall\" :: \"a\"(60L), \"D\"(n)); __builtin_unreachable();}",
        "one": "int y(void); int x(void) {return y();}",
        "two": "int z(void) {return 1;} int y(void) {return 1;}",
        "three": "int x(void) {return 2;} int w(void) {return 1;}",
        "four": "int z(void) {return 2;} int y(void) {return 3;}",
        "five": "int x(void) {return 0;} int z(void) {return 3;} int w(void) {return 2;}"}
    for name, code in sources.items():
        run("gcc", "-O1", "-fPIC", "-x", "c", "-c", "-", "-o", str(where/(name+".o")), source=code)
    for name, members in (("p", ("one", "two")), ("q", ("three", "four"))):
        run("ar", "rcs", str(where/f"lib{name}.a"), *(str(where/(m+".o")) for m in members))
    run("ld.bfd", "-shared", "-soname", "libr.so", "-o", str(where/"libr.so"), str(where/"five.o"))
    linkers = bench.linkers
    pairs = [((linkers["gnu"],), (linkers["reference"],)),
             ((linkers["lld"],), (linkers["reference"], "--flavor", "ld.lld"))]
    differ = 0
    for order in itertools.permutations(("main.o", "libp.a", "libq.a", "libr.so")):
        for flags in ((), ("--as-needed",), ("--start-group",)):
            seen = []
            for pair in pairs:
                got = []
                for command in pair:
                    out = where/"out"
                    out.unlink(missing_ok=True)
                    p = subprocess.run([*command, "-o", out, "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2",
                                        "-rpath", where, *flags, *(where/n for n in order),
                                        *(["--end-group"] if "--start-group" in flags else [])],
                                       capture_output=True, text=True)
                    got.append((observe(out)[0], re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(out))))
                               if p.returncode == 0 else "refused")
                require(got[0] == got[1], (order, flags, pair, got))
                seen.append(got[0])
            differ += seen[0] != seen[1]
    require(differ > 10, "the two orders should matter")


def unneeded(bench, where):
    """LLD drops an --as-needed library if only sections that it collects need it."""
    use = "jmp {}@PLT\n"
    start, dead = ".globl _start\n_start: ret\n", '.section .text.dead,"ax",@progbits\n'
    sources = {
        "library": ".globl spare, maybe\n.type spare,@function\n.type maybe,@function\nspare: ret\nmaybe: ret\n",
        "member": ".globl spare\nspare: ret\n",
        "start": start,
        "dead": start+dead+use.format("spare"),
        "live": start+use.format("spare"),
        "both": start+use.format("maybe")+dead+use.format("spare"),
        "weak": start+".weak spare\n"+use.format("spare"),
        "strong": dead+use.format("spare"),
        "debug": start+'.section .debug_info,"",@progbits\n.quad spare\n',
        "unwind": start.replace("ret", ".cfi_startproc\n.cfi_personality 0x9b,ref\nret\n.cfi_endproc")
                  + '.section .data.rel,"aw"\nref: .quad spare\n'}
    for name, code in sources.items():
        run("gcc", "-x", "assembler", "-c", "-", "-o", str(where/(name+".o")), source=code)
    run("ar", "rcs", str(where/"libmember.a"), str(where/"member.o"))
    run("ld.bfd", "-shared", "-soname", "libspare.so", "-o", str(where/"libspare.so"), str(where/"library.o"))
    linkers = bench.linkers
    commands = {"lld": (linkers["lld"],), "reference": (linkers["reference"], "--flavor", "ld.lld")}
    optional = ("--as-needed", "libspare.so")
    counts = set()
    for collected in ("--gc-sections", "--no-gc-sections"):
        for inputs in (("dead.o", *optional), ("live.o", *optional), ("both.o", *optional), ("weak.o", *optional),
                       ("weak.o", "strong.o", *optional), ("debug.o", *optional), ("unwind.o", *optional),
                       ("dead.o", *optional, "libmember.a"), ("dead.o", "libmember.a", *optional),
                       ("dead.o", *optional, "--no-as-needed", "libspare.so")):
            seen = {}
            for who, command in commands.items():
                run(*command, "-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", collected,
                    *(n if n.startswith("--") else str(where/n) for n in inputs), "-o", str(where/who))
                seen[who] = re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(where/who)))
            require(seen["lld"] == seen["reference"], (collected, inputs, seen))
            counts.add((collected, inputs[0], len(seen["lld"])))
    require({("--gc-sections", "dead.o", 0), ("--no-gc-sections", "dead.o", 1)} <= counts, counts)


def sheltered(bench, where):
    """A library cannot supply a name that an object wants from the same output, so `--as-needed` drops it."""
    use = ".globl _start\n{}_start: movq __start_probes@GOTPCREL(%rip),%rax\nret\n"
    sources = {"plain": use.format(""), "hidden": use.format(".hidden __start_probes\n"), "protected": use.format(".protected __start_probes\n"),
               "probes": '.section probes,"aw"\n.quad 1\n', "library": ".globl __start_probes\n.data\n__start_probes: .quad 1\n"}
    for name, code in sources.items():
        run("gcc", "-x", "assembler", "-c", "-", "-o", str(where/(name+".o")), source=code)
    run("ld.bfd", "-shared", "-soname", "libprobes.so", "-o", str(where/"libprobes.so"), str(where/"library.o"))
    linkers = bench.linkers
    counts = set()
    for other, own in (("gnu", ()), ("lld", ("--flavor", "ld.lld"))):
        for use in ("plain", "hidden", "protected"):
            seen = []
            for command in ([linkers[other]], [linkers["reference"], *own]):
                run(*command, "-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2", str(where/(use+".o")),
                    str(where/"probes.o"), "--as-needed", str(where/"libprobes.so"), "-o", str(where/"out"))
                seen.append(re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(where/"out"))))
            require(seen[0] == seen[1], (other, use, seen))
            counts.add((use, len(seen[0])))
    require({("plain", 1), ("hidden", 0), ("protected", 0)} <= counts, counts)
    # The same if the object has a COMMON symbol, which the library's data would replace.
    run("gcc", "-x", "assembler", "-c", "-", "-o", str(where/"common.o"), source=".comm __start_probes,8,8\n")
    counts = set()
    for use in ("plain", "hidden", "protected"):
        seen = []
        for who in ("gnu", "reference"):
            run(linkers[who], "-shared", str(where/(use+".o")), str(where/"common.o"), "--as-needed", str(where/"libprobes.so"), "-o", str(where/"out"))
            seen.append(re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(where/"out"))))
        require(seen[0] == seen[1], (use, seen))
        counts.add((use, len(seen[0])))
    require(counts == {("plain", 1), ("hidden", 0), ("protected", 0)}, counts)


def expected(bench, where):
    """GNU ld leaves out a library that only another library needs, if the loader finds it through the others, even through one that is left out."""
    def make(name, code, *needs):
        run("gcc", "-shared", "-fPIC", "-nostdlib", f"-Wl,-soname,{name},--no-as-needed", "-o", str(where/name), "-x", "c", "-", "-x", "none",
            *(str(where/n) for n in needs), source=code)
    make("libC.so", "int s(void) {return 3;}")
    make("libB.so", "int b(void) {return 2;}", "libC.so")
    make("libA.so", "int s(void); int a(void) {return s();}", "libB.so")
    run("gcc", "-x", "assembler", "-c", "-", "-o", str(where/"main.o"), source=".globl _start\n_start: ret\n.data\n.quad a\n")
    kept = []
    for names in itertools.permutations(("libA.so", "libB.so", "libC.so")):
        seen = []
        for who in ("gnu", "reference"):
            run(bench.linkers[who], "-shared", str(where/"main.o"), "--as-needed", *(str(where/n) for n in names), "-o", str(where/"out"))
            seen.append(re.findall(r"NEEDED.*\[(.*)\]", run("readelf", "-dW", str(where/"out"))))
        require(seen[0] == seen[1], (names, seen))
        kept.append(len(seen[0]))
    require(set(kept) == {1, 2}, kept)


def tentative(bench, where):
    """GNU ld loads a member that initializes a tentative definition, and LLD does not."""
    build = ["gcc", "-O1", "-fPIC", "-fcommon", "-x", "c", "-c", "-", "-o"]
    run(*build, str(where/"main.o"), source="""
        int x; extern __attribute__((weak)) int loaded;
        void _start(void) {long n = 1+2*(&loaded != 0);
        __asm__ volatile ("syscall" :: "a"(60L), "D"(n)); __builtin_unreachable();}""")
    linkers, seen = bench.linkers, set()
    for i, code in enumerate(("int x = 5;", "int x = 0;", "const int x = 5;", "__attribute__((weak)) int x = 5;", "int x[9];",
                              "void x(void) {}", '__asm__(".globl x\\nx = 7");',
                              '__asm__(".pushsection .data\\n.type x,@gnu_unique_object\\nx: .long 5\\n.size x,4\\n.popsection");')):
        run(*build, str(where/"member.o"), source=code+" int loaded = 1;")
        (where/"libx.a").unlink(missing_ok=True)
        run("ar", "rcs", str(where/"libx.a"), str(where/"member.o"))
        for flags in ((), ("-pie",), ("-shared",)):
            for other, own in ((("gnu", ()), ("lld", ("--flavor", "ld.lld")))):
                got = []
                for command in ([linkers[other]], [linkers["reference"], *own]):
                    out = where/"out"
                    run(*command, "-o", str(out), "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", *flags,
                        str(where/"main.o"), str(where/"libx.a"))
                    # The loader also has to find the same variable, or a number (`x = 7`) with the type and size of the variable.
                    x = [r.split()[2:5] for r in run("readelf", "-W", "--dyn-syms", str(out)).splitlines() if r.endswith(" x")]
                    got.append((bool(re.search(r"\b[1-9]\d* loaded$|OBJECT .* loaded$", run("readelf", "-sW", str(out)), re.M)), x))
                require(got[0] == got[1], (i, code, flags, other, got))
                seen.add((other, got[0][0]))
    require(seen == {("gnu", True), ("gnu", False), ("lld", False)}, seen)


def behind(bench, where):
    """A library that the link leaves out, but which another one loads, can ask the program for a definition."""
    main, middle, last = compile_all("gcc", [
        "int middle(void); int hook(void){return 42;} int main(void){return middle();}",
        "int last(void); int middle(void){return last();}", "int hook(void); int last(void){return hook();}"], ["-fPIC"], where)
    bench.link("gnu", where/"liblast.so", "gcc", "-shared", "-Wl,-soname,liblast.so", last)
    bench.link("gnu", where/"libmiddle.so", "gcc", "-shared", f"-Wl,-soname,libmiddle.so,--no-as-needed,-rpath,{where}", middle, str(where/"liblast.so"))
    for name in bench.linkers:
        for flags in ([], ["-Wl,--gc-sections"], ["-Wl,--icf=all"]):
            if flags == ["-Wl,--icf=all"] and name == "gnu":
                continue
            out = where/name
            bench.link(name, out, "gcc", f"-Wl,-rpath,{where},--as-needed", *flags, main, str(where/"libmiddle.so"), str(where/"liblast.so"))
            require("liblast.so" not in run("readelf", "-dW", str(out)), (name, flags))
            require(subprocess.run([out]).returncode == 42, (name, flags))


def nested(bench, where):
    """A thin archive that lists the members of a regular one."""
    objects = compile_all("gcc", [USES, "int live(void) {return 7;}", "int unused;"], [], where)
    subprocess.run(["ar", "rcs", "inner.a", "s2.o", "s1.o"], cwd=where, check=True)
    subprocess.run(["ar", "rcsT", "liblive.a", "inner.a"], cwd=where, check=True)
    require(b"/0:" in (where/"liblive.a").read_bytes(), "expected a member inside another archive")
    # LLD does not read these.
    out = compare(bench, where, lambda who, out: bench.link(who, out, "gcc", objects[0], f"-L{where}", "-llive"), skip=("lld",))
    require(observe(out)[1] == b"7\n", "wrong member")


def marked(bench, where):
    """An unwind record after a zero length, as `ld.lld -r` writes if crtend.o comes first. No linker lets the program unwind from there."""
    (where/"walk.c").write_text("""#include <stdio.h>
#include <unwind.h>
static _Unwind_Reason_Code count(struct _Unwind_Context *c, void *n) { ++*(int *)n; return _URC_NO_REASON; }
int main(void) { int n = 0; _Unwind_Backtrace(count, &n); printf("%d\\n", n); }
""")
    text = run("gcc", "-O0", "-fno-dwarf2-cfi-asm", "-S", str(where/"walk.c"), "-o", "-")
    head, tail = text.split(".section\t.eh_frame", 1)
    line, tail = tail.split("\n", 1)
    (where/"walk.s").write_text(f"{head}.section\t.eh_frame{line}\n\t.long 0\n{tail}")
    run("gcc", "-c", str(where/"walk.s"), "-o", str(where/"walk.o"))
    # LLD refuses the file, and so does Bald, which drops the record in GNU mode.
    out = compare(bench, where, lambda who, out: bench.link(who, out, "gcc", str(where/"walk.o")), skip=("bald", "lld"))
    require(observe(out)[1] == b"1\n", "the program found a record after the zero length")
    for who in ("bald", "lld"):
        bench.link(who, where/"refused", "gcc", str(where/"walk.o"), failure="relocation is not in any piece")
    (where/"ld.bfd").symlink_to(bench.linkers["bald"])
    run(where/"ld.bfd", *bench.argv("gcc", str(where/"walk.o"), "-o", str(where/"dropped")))
    require(observe(where/"dropped")[1] == b"1\n", "Bald found a record after the zero length")


def versions(bench, where):
    """Copies of two versions of one name, from one library or from two.
    LLD 18 gives both versions the same storage."""
    asm = {"old": ".globl old\n.type old,@object\n.size old,8\n.symver old,count@V1,remove\nold: .quad 11\n",
           "new": ".globl new\n.type new,@object\n.size new,8\n.symver new,count@@V2,remove\nnew: .quad 7\n"}
    (where/"map").write_text("V1 {}; V2 {} V1;")
    for name, parts in (("both", ("old", "new")), ("first", ("old",)), ("last", ("new",))):
        obj = where/f"{name}.o"
        run("as", "-o", str(obj), source=".data\n"+"".join(asm[p] for p in parts))
        run("ld.bfd", "-shared", "-soname", f"lib{name}.so", f"--version-script={where/'map'}",
            "-o", str(where/f"lib{name}.so"), str(obj))
    code = ('extern long count, previous; __asm__(".symver previous,count@V1");'
            'int main(void) {long a = previous, b = count; count = 42; return a*2+b+previous-count;}')
    client = compile_all("gcc", [code], ["-O1", "-fno-pie"], where)
    for libs in (("both",), ("first", "last"), ("last", "first")):
        here = where/"-".join(libs)
        here.mkdir()
        out = compare(bench, here, lambda who, out: bench.link(who, out, "gcc", "-no-pie", *client, f"-L{where}",
                                                               *(f"-l{x}" for x in libs), f"-Wl,-rpath,{where}"),
                      skip=("lld",))
        require(observe(out)[0] == (22+7+11-42) % 256, (libs, observe(out)))


def aliases(bench, where):
    """More names of a copied variable: a longer one, and one that an earlier library also has."""
    for name, code in (("names", "    .globl count, twin\n    .type count,@object\n    .type twin,@object\ncount:\ntwin: .quad 7,42\n"
                                 "    .size count,8\n    .size twin,16\n    .text\n    .globl read_twin\n    .type read_twin,@function\n"
                                 "read_twin: mov twin@GOTPCREL(%rip),%rax\n    mov NUMBER(%rax),%eax\n    ret\n"),
                       ("shadow", "    .globl twin\n    .type twin,@object\n    .size twin,8\ntwin: .quad 42\n")):
        for number in (0, 8):
            obj, out = where/f"{name}{number}.o", where/f"lib{name}{number}.so"
            run("as", "-o", str(obj), source=".data\n"+code.replace("NUMBER", str(number)))
            run("ld.bfd", "-shared", "-soname", out.name, "-o", str(out), str(obj))
    code = "extern long count; extern int read_twin(void); int main(void) {count = 29; return read_twin();}"
    client = compile_all("gcc", [code], ["-O1", "-fno-pie"], where)
    for libs in (("names8",), ("shadow0", "names0"), ("names0", "shadow0")):
        here = where/"-".join(libs)
        here.mkdir()
        # LLD copies only the short name and always publishes both. GNU ld never publishes the second.
        skip = ("lld",) if libs[0] == "shadow0" else ("lld", "gnu")
        out = compare(bench, here, lambda who, out: bench.link(who, out, "gcc", "-no-pie", *client, f"-L{where}", "-Wl,--no-as-needed",
                                                               *(f"-l{x}" for x in libs), f"-Wl,-rpath,{where}"), skip=skip)
        require(observe(out)[0] == (29 if libs == ("names0", "shadow0") else 42), (libs, observe(out)))


def repairs(bench, where):
    """An update of any earlier file gives the bytes of a new link."""
    objects = compile_all("gcc", [SORT, WORK], ["-O2", "-fPIC"], where)
    other = compile_all("gcc", [START], ["-fcommon", "-fPIC"], where)
    for kind in ("-pie", "-no-pie", "-static", "-static-pie", "-shared"):
        def link(name, files, *flags):
            out = where/(name+kind)
            # Only LLD accepts .preinit_array in a library.
            flags += ("-Wl,--flavor,ld.lld",) if kind == "-shared" else ()
            text = bench.link("reference", out, "gcc", kind, *files, "-lm", *flags)
            return out.read_bytes(), text
        fresh, _ = link("fresh", objects)
        old, _ = link("old", other)
        previous = where/"previous"
        for data, stores in ((fresh, False), (old, True), (b"", True), (fresh[:5000], True),
                             (fresh+bytes(9999), True), (fresh+b"x"*9999, True)):
            previous.write_bytes(data)
            got, text = link("repaired", objects, f"-Wl,--repair,{previous}")
            require(got == fresh and (" with 0 stores" in text) != stores, (kind, len(data), text))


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
        ("int g(void){return 1;}", ["-m32"], "expected a file for x86-64"),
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
    # Nothing would run this. LLD accepts it.
    (where/"early").mkdir()
    early = compile_all("gcc", ['void f(void) {} __attribute__((section(".preinit_array"),used)) void (*p)(void) = f;'], ["-fPIC"], where/"early")
    refuse(".preinit_array is not allowed in a shared library", "gcc", "-shared", *early)
    bench.link("reference", out, *late, "-Wl,--allow-shlib-undefined")
    # A library that another one loads defines the name without being needed here.
    for name, code, needs in (("absent", "int absent(void){return 1;}", []), ("middle", "int middle(void){return 1;}", ["absent"])):
        obj = compile_all("gcc", [code], ["-fPIC"], where/"1")
        bench.link("gnu", where/f"lib{name}.so", "gcc", "-shared", f"-Wl,--no-as-needed,-soname,lib{name}.so", *obj,
                   *(where/f"lib{n}.so" for n in needs))
    late += [str(where/"libmiddle.so"), "-Wl,--as-needed", str(where/"libabsent.so")]
    for who in ("gnu", "reference"):
        bench.link(who, out, *late)
        require("libabsent.so" not in run("readelf", "-dW", str(out)), who)
    # GNU ld looks at every library, needed or not.
    (where/"thread").mkdir()
    thread = compile_all("gcc", ["__thread int state = 1; int first(void){return 1;}", "int state = 2; int second(void){return 2;}",
                                 "extern __thread int state; int first(void), second(void); int main(void){return state+first()+second();}"], ["-fPIC"], where/"thread")
    for i in (0, 1):
        bench.link("gnu", where/f"libthread{i}.so", "gcc", "-shared", thread[i])
    refuse("state is thread-local in one definition and not in another", "gcc", thread[2], *(str(where/f"libthread{i}.so") for i in (0, 1)))
    out.unlink()
    refuse("-lnowhere", "gcc", *good, "-lnowhere")
    refuse("--no-such-option", "gcc", *good, "-Wl,--no-such-option")
    # Some drivers always name a loader. A static program has no use for it.
    bench.link("reference", out, "gcc", "-static", "-Wl,--dynamic-linker=/lib/ld.so", *good)
    run(out)
    out.unlink()
    for static in ("-static", "-static-pie"):
        refuse("shared library in a static", "gcc", static, *good, str(where/"libopen.so"))
    # The code around a TLS descriptor has to be one of the known forms.
    odd = where/"odd"
    odd.mkdir()
    code = "__thread int t; __asm__(\".text\\n.globl odd\\nodd: movq t@tlsdesc(%rip), %rax\\nret\");"
    refuse("unrecognized TLS instruction sequence", "gcc", "-static-pie", *good, *compile_all("gcc", [code], ["-fPIC"], odd))
    (where/"libbad.so").write_text("SECTIONS { }")
    refuse("unsupported syntax in library script", "gcc", *good, f"-L{where}", "-lbad")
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


def drive(collect, what):
    """Run the named cases that `collect` makes from the options."""
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--only", help="run the cases whose name contains this text")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    options = parser.parse_args()
    bench = Bench(options.reference.resolve(), options.bald.resolve())
    cases = collect(options)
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
    print(f"{len(cases)} {what} cases passed")


def collect(options):
    cases = {f.__name__: f for f in (libraries, plugins, searches, bsd, names, orders, unneeded, sheltered, expected, tentative, behind, nested, marked, versions,
                                     aliases, repairs, refusals)}
    for name, cc, sources, flags, ld, envs in programs(options.clang):
        def program(bench, where, cc=cc, sources=sources, flags=flags, ld=ld, envs=envs):
            objects = compile_all(cc, sources, flags, where)
            compare(bench, where, lambda who, out: bench.link(who, out, cc, *objects, *ld), envs=envs,
                    skip=("lld",) if sources == [OLD] else ())
        cases[name] = program
    return cases


if __name__ == "__main__":
    drive(collect, "system link")
