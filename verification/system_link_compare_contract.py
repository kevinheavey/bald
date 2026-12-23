"""Compare the files of four linkers for the features that programs and libraries rely on.

Each case is one command, or a few, from the Rust validator's contract for hosted
executables and shared libraries. Every linker gets it, the file must run, and the
Lean linker must find the same meaning. Then each field that the loader reads is
damaged, one at a time, and every damaged file has to be rejected.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

from link_dynamic import sections
from link_reference_tools import require, run, verdicts
from system_link import Bench, compile_all

STACK = '\n.section .note.GNU-stack,"",@progbits\n'

VERSIONED = """
int first(void) { return 1; }
int second(void) { return 2; }
static int helper(void) { return second()+10; }
int extra(void) { return helper(); }
int private(void) { return 5; }
long count = 6;
__asm__(".symver first,api@V1");
__asm__(".symver second,api@@V2");
"""
MAP = "V1 { global: api; local: *; };\nV2 { global: api; ex*; count; } V1;\n"
CLIENT = """
int api(void), previous(void), extra(void);
extern long count;
__asm__(".symver previous,api@V1");
int main(void) { return api() != 2 || previous() != 1 || extra() != 12 || count != 6; }
"""

EXPORTS = """
#include <stddef.h>
int called(int n), ask(void);
__attribute__((visibility("hidden"))) int inner(int n) { return n*3; }
int data_shown = 4, zero_shown[3];
__thread int thread_shown = 9;
const char text_shown[] = "shown";
int callback(int n) { return inner(n)+data_shown; }
int unused_shown(void) { return thread_shown; }
/* This definition also takes the place of the library's own. */
int shadowed = 21;
int main(void) { return called(2) != 10 || ask() != 21; }
"""
ASKS = """
extern int callback(int) __attribute__((weak));
int shadowed = 20;
int called(int n) { return callback ? callback(n) : 10; }
int ask(void) { return shadowed; }
"""

SOURCE_DATA = """
int plain[4] = {1, 2, 3, 4};
extern int weak_name[4] __attribute__((weak, alias("plain")));
const long fixed[2] = {5, 6};
long *const table[2] = {(long *)&fixed[0], (long *)&fixed[1]};
int own_view(void) { return plain[1]; }
"""
COPIES = """
#include <stdio.h>
extern int plain[4]; extern const long fixed[2]; extern long *const table[2]; extern char **environ;
int *by_got(void); int own_view(void);
int main(void) {
    plain[1] = 40;
    return by_got()[1] != 40 || own_view() != 40 || fixed[1] != 6 || *table[1] != 6 || !stdout || !environ;
}
"""
BY_GOT = "extern int weak_name[4]; int *by_got(void) { return weak_name; }"

RESOLVERS = """
static int fast(int n) { return n+1; }
static int slow(int n) { return n+2; }
static int (*pick(void))(int) { return fast; }
static int (*other(void))(int) { return slow; }
int shown(int) __attribute__((ifunc("pick")));
__attribute__((visibility("hidden"))) int inside(int) __attribute__((ifunc("other")));
int (*pointers[2])(int) = {shown, inside};
int through(int n) { return shown(n)+inside(n)+pointers[0](n)+pointers[1](n); }
int alike(void) { return pointers[0] == shown; }
"""
RESOLVED = """
int shown(int), through(int), alike(void);
static int here(int n) { return n+3; }
static int (*local(void))(int) { return here; }
static int mine(int) __attribute__((ifunc("local")));
int (*volatile taken)(int) = mine, (*volatile far_)(int) = shown;
int main(void) { return through(1) != 10 || taken(1) != 4 || mine(2) != 5 || far_(1) != 2 || !alike(); }
"""

WRAPPED = """
int service(int), __real_service(int);
int __wrap_service(int n) { return __real_service(n)+100; }
"""
WRAPS = "int service(int); int (*volatile p)(int) = service; int main(void) { return service(1) != 102 || p(2) != 103; }"

HOOKS = """
__attribute__((weak, visibility("hidden"))) void hook(void);
__attribute__((weak, visibility("hidden"))) extern int knob;
__attribute__((weak)) void open_hook(void);
int count;
int poll(void) { if (hook) hook(); if (open_hook) open_hook(); if (&knob) count += knob; return count; }
"""

COMMONS = """
int shared_[7]; __attribute__((visibility("hidden"))) long hidden_[3];
__attribute__((aligned(256))) char wide[10]; static int own[5]; int set = 1;
int *all(void) { hidden_[1] = 4; own[2] = 5; shared_[6] = 6; return shared_; }
int sum(void) { return hidden_[1]+own[2]+shared_[6]+(int)((long)wide%256); }
"""
COMMON_USER = "extern int shared_[7]; int *all(void); int sum(void); int main(void) { return all() != shared_ || sum() != 15; }"

BINDING = """
int data = 3;
int leaf(void) { return data; }
__attribute__((weak)) int soft(void) { return 1; }
int (*pointer)(void) = leaf;
int node(void) { return leaf()+soft()+pointer(); }
__attribute__((visibility("protected"))) int guarded(void) { return node(); }
"""

SHAPES = """
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
struct Shape { virtual ~Shape(); virtual double area() const = 0; virtual std::string name() const { return "shape"; } };
struct Square : virtual Shape { double side; explicit Square(double s) : side(s) {} double area() const override; };
template <class T> struct Counter { static int made; T value; explicit Counter(T v) : value(v) { ++made; } };
template <class T> int Counter<T>::made = 0;
inline int &tally() { static int n = 0; return n; }
struct Bad : std::runtime_error { using std::runtime_error::runtime_error; };
std::unique_ptr<Shape> make(double);
double checked(const Shape &);
"""
SHAPES_1 = SHAPES + """
Shape::~Shape() { ++tally(); }
double Square::area() const { return side*side; }
std::unique_ptr<Shape> make(double n) { Counter<int> c(1); return std::make_unique<Square>(n); }
double checked(const Shape &s) { if (s.area() > 100) throw Bad("too large: "+s.name()); return s.area(); }
"""
SHAPES_2 = SHAPES + """
#include <algorithm>
#include <iostream>
#include <thread>
static std::map<std::string, std::vector<double>> known = {{"a", {3, 1, 2}}, {"b", {}}};
int main() {
    Counter<int> c(2);
    auto s = make(3), t = make(20);
    auto *q = dynamic_cast<Square *>(s.get());
    std::sort(known["a"].begin(), known["a"].end());
    if (!q || checked(*s) != 9 || known["a"][0] != 1) return 1;
    int seen = 0;
    std::thread([&] { try { checked(*t); } catch (const std::runtime_error &e) { seen = std::string(e.what()) == "too large: shape"; } }).join();
    s.reset();
    std::cout << Counter<int>::made << ' ' << tally() << '\\n';
    return !(seen && Counter<int>::made == 3 && tally() == 1);
}
"""

TRACED = """
extern const char __start_xray_instr_map[], __stop_xray_instr_map[];
__attribute__((noinline)) int traced(int n) { return n*3; }
int unused(int n) { return n*5; }
int main(void) { return traced(2) != 6 || __start_xray_instr_map == __stop_xray_instr_map; }
"""

LARGE = """
#include <string.h>
static char big[100000]; int value = 3; const int fixed = 4; extern char **environ;
static int near_(int n) { return n+value+fixed; }
int (*volatile entry)(int) = near_;
int main(void) { big[99999] = 1; return entry(1) != 8 || near_(2) != 9 || strlen("four") != 4 || !environ || big[5]; }
"""

# A default version in the program itself answers for the plain name.
ALIAS = """
int impl(void) { return 8; }
__asm__(".symver impl,named@@V1");
"""
ALIAS_USER = "int named(void); int main(void) { return named() != 8; }"

RUST = """
use std::{collections::HashMap, sync::atomic::*};
pub static HITS: AtomicUsize = AtomicUsize::new(0);
#[no_mangle] pub extern "C" fn count_words(p: *const u8, n: usize) -> usize {
    let r = std::panic::catch_unwind(|| {
        let text = std::str::from_utf8(unsafe { std::slice::from_raw_parts(p, n) }).unwrap();
        let mut m = HashMap::new();
        for w in text.split(' ') { *m.entry(w).or_insert(0) += 1; }
        HITS.fetch_add(1, Ordering::Relaxed);
        m.len()
    });
    r.unwrap_or(999)
}
"""
RUST_USER = r"""
#include <stddef.h>
size_t count_words(const char *, size_t);
int main(void) { return count_words("a b a c", 7) != 3 || count_words("\xff", 1) != 999; }
"""
MACRO = """
extern crate proc_macro;
#[proc_macro] pub fn twice(t: proc_macro::TokenStream) -> proc_macro::TokenStream { let mut u = t.clone(); u.extend(t); u }
"""


class Case:
    """Link commands for every linker in one folder."""

    def __init__(self, bench, tool, where, clang, pool):
        self.bench, self.tool, self.where, self.clang, self.pool = bench, tool, where, clang, pool
        self.files = self.damaged = 0
        self.accepted = []

    def check(self, path, args, failure=None):
        return run(self.tool, path, *args, failure=failure)

    def file(self, name, text):
        (self.where/name).write_text(text)
        return str(self.where/name)

    def compile(self, name, source, *flags, cc="gcc"):
        folder = self.where/name
        folder.mkdir()
        return compile_all(cc, [source], list(flags), folder)[0]

    def link(self, name, *driver, who=None, execute=False, damage=True, other=None):
        """Link with each linker and compare. `other` changes the arguments, which must then not match."""
        outs = {}
        for tag in who or self.bench.linkers:
            out = self.where/f"{tag}-{name}"
            args = self.bench.argv(*driver, "-o", str(out))
            # Bald follows LLD by default, also in the order of archive members.
            seen = ["--flavor=ld.lld", *args] if tag in ("lld", "bald") else args
            run(self.bench.linkers[tag], *args)
            if execute:
                run(out)
            self.check(out, seen)
            self.files += 1
            if other:
                change, reason = other
                self.check(out, change(seen), failure=reason)
            if damage:
                self.damage(out, seen)
            outs[tag] = out
        return outs

    def damage(self, out, args):
        """Change each field that the loader reads for a name or a write."""
        good = out.read_bytes()
        table = sections(good)
        spots = []
        for name in (".rela.dyn", ".rela.plt"):
            at, size = table.get(name, (0, 0))
            rows = list(range(at, at+size, 24))
            kinds = {}
            for p in rows:
                kinds.setdefault(struct.unpack_from("<I", good, p+8)[0], []).append(p)
            for kind, same in kinds.items():
                for p in {same[0], same[-1]}:
                    # Requests for a GOT word and for a jump slot do the same, and the
                    # loader ignores their addends and those of a copy and a module. A
                    # copy can go by any name of its variable, and those are often neighbors.
                    spots += [(p, 8), (p+8, 1 if kind not in (6, 7) else 2)] + ([(p+12, 64 if kind == 5 else 1)] if kind not in (8, 37) else []) + \
                        ([(p+16, 1)] if kind not in (5, 6, 7, 16) else [])
        if ".relr.dyn" in table:
            # The table starts with the address of a pointer.
            at, _ = table[".relr.dyn"]
            pointer, = struct.unpack_from("<Q", good, at)
            header, count = struct.unpack_from("<Q", good, 32)[0], struct.unpack_from("<H", good, 56)[0]
            parts = [struct.unpack_from("<QQQQ", good, header+56*i+8) for i in range(count)
                     if struct.unpack_from("<I", good, header+56*i)[0] == 1]
            offset, address = next((o, a) for o, a, _, size in parts if a <= pointer < a+size)
            spots += [(at, 8), (pointer-address+offset, 1)]
        names, _ = table[".dynsym"]
        rows = table[".dynsym"][1]//24
        versions = table.get(".gnu.version")
        used = {struct.unpack_from("<I", good, p+12)[0] for name in (".rela.dyn", ".rela.plt")
                for at, size in [table.get(name, (0, 0))] for p in range(at, at+size, 24)}
        kinds = {}
        for i in range(1, rows):
            info, section = struct.unpack_from("<BxH", good, names+24*i+4)
            made = section and info % 16 == 0 or section == 0xfff1
            # Nothing asks for what a linker adds by itself, or for a row that no relocation names.
            if info >> 4 != 0 and not made and (section or i in used):
                kinds.setdefault((info, section > 0), []).append(i)
        for (info, section), same in kinds.items():
            for i in {same[0], same[-1]}:
                p = names+24*i
                spots.append((p, 1))
                if section and info % 16:
                    spots += [(p+4, 1), (p+8, 1), (p+16, 1)]
                # Without a version, zero and one mean the same to a request.
                if versions and info >> 4 == 1 and (section or good[versions[0]+2*i] > 1):
                    spots.append((versions[0]+2*i, 1))

        def change(spot, bit):
            bad = bytearray(good)
            bad[spot] ^= bit
            return bad

        def accepted(some):
            found = verdicts(self.tool, out, good, (change(*x) for x in some), args)
            return [x for x, reason in zip(some, found, strict=True) if reason is None]
        # There are thousands of these.
        for some in self.pool.map(accepted, [spots[i:i+32] for i in range(0, len(spots), 32)]):
            for spot, bit in some:
                part = next((n for n, (a, size) in table.items() if a <= spot < a+size), "?")
                self.accepted.append(f"{out.name} {part}+{spot-table.get(part, (0, 0))[0]:#x} ({bit})")
        self.damaged += len(spots)


def versions(c):
    script = c.file("map", MAP)
    changed = c.file("map2", MAP.replace("ex*", "ex*; private"))
    obj = c.compile("lib", VERSIONED, "-O2", "-fPIC")
    user = c.compile("user", CLIENT, "-O2", "-fPIE")
    libs = c.link("api.so", "gcc", "-shared", obj, f"-Wl,--version-script={script},-soname,api.so",
                  other=(lambda a: [x.replace(script, changed) for x in a], "missing or ambiguous export `private'"))
    for tag, lib in libs.items():
        folder = c.where/f"for-{tag}"
        folder.mkdir()
        shutil.copy(lib, folder/"api.so")
        c.link(f"client-{tag}", "gcc", "-pie", user, str(folder/"api.so"), f"-Wl,-rpath,{folder}", execute=True,
               damage=tag == "gnu")


def exports(c):
    library = str(c.where/"libasks.so")
    run("gcc", "-shared", c.compile("asks", ASKS, "-O2", "-fPIC"), "-Wl,-soname,libasks.so", "-o", library)
    listed = c.file("list", "{ callback; zero_*; };")
    script = c.file("map", "{ global: callback; data_*; shadowed; local: *; };")
    for pie in ("pie", "no-pie"):
        obj = c.compile(pie, EXPORTS, "-O2", "-ffunction-sections", "-fdata-sections", "-f"+("" if pie == "pie" else "no-")+"pie")
        for name, flags in {"none": [], "all": ["-Wl,--export-dynamic,--gc-sections"], "off": ["-Wl,-E,--no-export-dynamic"],
                            "one": ["-Wl,--export-dynamic-symbol=unused_shown,--gc-sections"],
                            "glob": ["-Wl,--export-dynamic-symbol=*_shown"],
                            "list": [f"-Wl,--dynamic-list={listed}"],
                            "map": [f"-Wl,-E,--version-script={script}"]}.items():
            c.link(f"{pie}-{name}", "gcc", "-"+pie, obj, library, f"-Wl,-rpath,{c.where}", *flags, execute=True,
                   damage=(pie, name) in (("pie", "all"), ("no-pie", "map")))


def copies(c):
    library = str(c.where/"libdata.so")
    run("gcc", "-shared", c.compile("data", SOURCE_DATA, "-O2", "-fPIC"), "-Wl,-soname,libdata.so", "-o", library)
    direct = c.compile("direct", COPIES, "-O2", "-fno-pie")
    got = c.compile("got", BY_GOT, "-O2", "-fPIC")
    pic = c.compile("pic", COPIES, "-O2", "-fPIC")
    end = [library, f"-Wl,-rpath,{c.where}"]
    c.link("copy", "gcc", "-no-pie", direct, got, *end, execute=True)
    c.link("pie", "gcc", "-pie", c.compile("near", COPIES, "-O2", "-fPIE", "-mno-direct-extern-access"), got, *end, execute=True)
    c.link("nocopy", "gcc", "-pie", pic, got, "-Wl,-z,nocopyreloc", *end, execute=True)


def resolvers(c):
    obj = c.compile("lib", RESOLVERS, "-O2", "-fPIC")
    for name, flags in {"lib.so": [], "symbolic.so": ["-Wl,-Bsymbolic"]}.items():
        c.link(name, "gcc", "-shared", obj, *flags)
    library = str(c.where/"libpick.so")
    run("gcc", "-shared", obj, "-Wl,-soname,libpick.so", "-o", library)
    for pie in ("pie", "no-pie"):
        user = c.compile(pie, RESOLVED, "-O2", "-f"+("" if pie == "pie" else "no-")+"pie")
        for plt in ("lazy", "now"):
            c.link(f"{pie}-{plt}", "gcc", "-"+pie, user, library, f"-Wl,-rpath,{c.where},-z,{plt}", execute=True)
            c.link(f"{pie}-{plt}-own", "gcc", "-"+pie, user, obj, f"-Wl,-z,{plt}", execute=True, damage=False)


def wrapping(c):
    service = c.compile("service", "int service(int n) { return n+1; }", "-O2", "-fPIC")
    wrapper = c.compile("wrapper", WRAPPED, "-O2", "-fPIC")
    archive, library = str(c.where/"libwrap.a"), str(c.where/"libservice.so")
    run("ar", "rcs", archive, wrapper, service)
    run("gcc", "-shared", service, "-Wl,-soname,libservice.so", "-o", library)
    main = c.compile("main", WRAPS, "-O2", "-fPIE")
    without = (lambda a: [x for x in a if x != "--wrap=service"], "link-reference: ")
    c.link("archive", "gcc", main, archive, "-Wl,--wrap=service", execute=True, other=without)
    c.link("library", "gcc", main, wrapper, library, f"-Wl,--wrap=service,-rpath,{c.where}", execute=True)


def hooks(c):
    for name, flags in {"plt": [], "noplt": ["-fno-plt"], "old": ["-Wa,-mrelax-relocations=no"]}.items():
        obj = c.compile(name, HOOKS, "-O2", "-fPIC", *flags)
        c.link(name+".so", "gcc", "-shared", obj)
        c.link(name+"-relr.so", "gcc", "-shared", obj, "-Wl,-z,pack-relative-relocs", damage=False)


def commons(c):
    objs = [c.compile("lib", COMMONS, "-O2", "-fPIC", "-fcommon"), c.compile("user", COMMON_USER, "-O2", "-fPIC", "-fcommon")]
    for pie in ("-pie", "-no-pie"):
        for name, flags in {"": [], "-E": ["-Wl,-E"], "-gc": ["-Wl,--gc-sections"], "-sort": ["-Wl,--sort-common"]}.items():
            c.link("main"+pie+name, "gcc", pie, *objs, *flags, execute=True, damage=name == "-E")
    c.link("lib.so", "gcc", "-shared", objs[0])


def binding(c):
    obj = c.compile("lib", BINDING, "-O2", "-fPIC")
    styles = ["-Wl,-Bsymbolic", "-Wl,-Bsymbolic-functions", "-Wl,--hash-style=sysv", "-Wl,--hash-style=gnu", "-Wl,--hash-style=both,-z,now",
              "-Wl,-z,pack-relative-relocs", "-Wl,-Bsymbolic-functions,-z,now,--gc-sections"]
    for n, flag in enumerate(styles):
        c.link(f"{n}.so", "gcc", "-shared", obj, flag, "-Wl,-soname,lib.so")
    fold = c.compile("fold", "int g(int); int a(int n) { return g(n)*7; } int b(int n) { return g(n)*7; }",
                     "-O2", "-fPIC", "-ffunction-sections", cc=c.clang)
    # Exports have an address that others can compare, so only `all` folds them.
    for mode in ("safe", "all"):
        c.link(f"icf-{mode}.so", "gcc", "-shared", fold, "-Wl,--icf="+mode, who=("lld", "bald", "reference"))


def cxx(c):
    release = ["-O2", "-DNDEBUG", "-ffunction-sections", "-fdata-sections", "-fvisibility-inlines-hidden"]
    for cc in ("g++", str(Path(c.clang).with_name(Path(c.clang).name.replace("clang", "clang++")))):
        tag = "gcc" if cc == "g++" else "clang"
        one, two = (c.compile(f"{tag}{n}", s, *release, "-fPIC", cc=cc) for n, s in enumerate((SHAPES_1, SHAPES_2)))
        c.link(tag, "g++", one, two, "-Wl,--gc-sections,-O1", "-pthread", execute=True, damage=False)
        c.link(tag+"-no-pie", "g++", "-no-pie", one, two, "-Wl,-z,lazy", execute=True, damage=False)
        library = str(c.where/f"lib{tag}.so")
        c.link(tag+".so", "g++", "-shared", one, "-Wl,-O1,-Bsymbolic-functions", damage=False)
        run("g++", "-shared", one, f"-Wl,-soname,lib{tag}.so", "-o", library)
        c.link(tag+"-user", "g++", two, library, f"-Wl,-rpath,{c.where}", execute=True, damage=False)


def tracing(c):
    flags = ["-O2", "-ffunction-sections", "-fPIE", "-fxray-instrument", "-fxray-instruction-threshold=1"]
    obj = c.compile("obj", TRACED, *flags, cc=c.clang)
    c.link("traced", "gcc", obj, execute=True, damage=False)
    # GNU ld drops the maps of functions that it keeps.
    c.link("traced-gc", "gcc", obj, "-Wl,--gc-sections", who=("lld", "bald", "reference"), execute=True, damage=False)


def models(c):
    for model in ("medium", "large"):
        for pic in ("-fno-pie", "-fPIC"):
            obj = c.compile(model+pic, LARGE, "-O2", "-mcmodel="+model, pic)
            c.link(f"{model}{pic}", "gcc", "-no-pie", obj, execute=True, damage=False)
            if pic == "-fPIC":
                c.link(f"{model}-pie", "gcc", "-pie", obj, execute=True, damage=False)


def aliases(c):
    objs = [c.compile("impl", ALIAS, "-O2", "-fPIE"), c.compile("user", ALIAS_USER, "-O2", "-fPIE")]
    script = c.file("map", "V1 { global: named; };")
    c.link("alias", "gcc", *objs, "-Wl,--gc-sections", f"-Wl,--version-script={script}", execute=True)


def sections_(c):
    """More sections than fit in the usual field of a symbol."""
    n = 66000
    body = [f'.section .text.f{i},"ax"\nf{i}: ret\n' for i in range(n)]
    source = "".join(body)+f".text\n.globl main\nmain: call f0\ncall f{n-1}\nlea f{n//2}(%rip),%rcx\ncall *%rcx\nxor %eax,%eax\nret\n"+STACK
    obj = str(c.where/"many.o")
    run("as", "-o", obj, source=source)
    c.link("many", "gcc", obj, "-Wl,--gc-sections", execute=True, damage=False)


# The size of a symbol, an address with 16 bits and an empty table that GCC's startup files walk.
FIELDS = """.globl _start
_start: ret
.long shared@size+4
.quad shared@size-2
.word small-107
lea .tm_clone_table(%rip),%rdi
lea __TMC_END__(%rip),%rax
ret
.section .tm_clone_table,"aw",@progbits
"""
OTHERS = """.globl shared,small,__TMC_END__
.comm shared,24,16
small = 7
.hidden __TMC_END__
.section .tm_clone_table,"aw",@progbits
__TMC_END__:
"""
HOOK = """.weak {0}
.hidden {0}
.globl main
main: mov {0}@GOTPCREL(%rip),%rcx
xor %eax,%eax
or saved(%rip),%rcx
setne %al
ret
"""
SAVED = """.weak {0}
.hidden {0}
.globl saved
.hidden saved
.data
.p2align 3
saved: .quad {0}
"""
LIMITS = "int stored = 1, empty[9]; int main(void) { return stored+empty[8]-1; }"


def fields(c):
    """Fields that no loader needs, and that only the code around them uses."""
    objs = [str(c.where/"use.o"), str(c.where/"other.o")]
    for obj, text in zip(objs, (FIELDS, OTHERS)):
        run("as", "-o", obj, source=text+STACK)
    for tag, linker in c.bench.linkers.items():
        out, args = c.where/tag, ["-static", *objs, "-o", str(c.where/tag)]
        flavor = ["--flavor=ld.lld"] if tag in ("lld", "bald") else []
        run(linker, *args)
        c.check(out, flavor+args)
        good = out.read_bytes()
        at = good.index(struct.pack("<BIqh", 0xc3, 28, 22, -100))
        for spot, reason in ((1, "size of `shared' differs"), (5, "size of `shared' differs"), (13, "reference to `small' differs"),
                             (18, "two addresses for"), (25, "two addresses for")):
            bad = bytearray(good)
            # Eight bytes away, in the same segment.
            bad[at+spot] ^= 8
            c.where.joinpath("bad").write_bytes(bad)
            c.check(c.where/"bad", flavor+args, failure=reason)
        c.files, c.damaged = c.files+1, c.damaged+5


def nulls(c):
    """The start of a movable file is not a null pointer, neither in code nor in data."""
    for name, text in (("main", HOOK), ("data", SAVED)):
        for which in ("hook", "__ehdr_start"):
            run("as", "-o", str(c.where/f"{name}-{which}.o"), source=text.format(which)+STACK)
    good, code, data = ([str(c.where/f"main-{a}.o"), str(c.where/f"data-{b}.o")] for a, b in
                        (("hook", "hook"), ("__ehdr_start", "hook"), ("hook", "__ehdr_start")))
    c.link("hook", "gcc", "-pie", *good, execute=True, damage=False)
    for name, objs in (("code", code), ("data", data)):
        for tag, linker in c.bench.linkers.items():
            out = c.where/f"{tag}-{name}"
            run(linker, *c.bench.argv("gcc", "-pie", *objs, "-o", str(out)))
            require(subprocess.run([out]).returncode == 1, (tag, name, "the start of the file is a null pointer"))
            args = c.bench.argv("gcc", "-pie", *good, "-o", str(out))
            c.check(out, ["--flavor=ld.lld", *args] if tag in ("lld", "bald") else args, failure="reference to `hook' differs")
            c.damaged += 1


def limits(c):
    """GNU ld exports the limits of a program for its libraries."""
    obj = c.compile("obj", LIMITS, "-O0", "-fPIE")
    for tag, out in c.link("limits", "gcc", "-pie", "-rdynamic", obj, execute=True, damage=False).items():
        args = c.bench.argv("gcc", "-pie", "-rdynamic", obj, "-o", str(out))
        good = out.read_bytes()
        (names, size), (text, _) = (sections(good)[n] for n in (".dynsym", ".dynstr"))
        inside = next(int(row.split()[0], 16)+4 for row in run("nm", str(out)).splitlines() if row.endswith(" empty"))
        for p in range(names, names+size, 24):
            name = good[text+struct.unpack_from("<I", good, p)[0]:].split(b"\0")[0].decode()
            if name in ("_edata", "__bss_start", "_end"):
                bad = bytearray(good)
                struct.pack_into("<Q", bad, p+8, inside)
                c.where.joinpath("bad").write_bytes(bad)
                c.check(c.where/"bad", ["--flavor=ld.lld", *args] if tag in ("lld", "bald") else args,
                        failure=f"exported `{name}' cuts through a section")
                c.damaged += 1


RECORD = f"""#!{sys.executable}
import json, os, shutil, sys
from pathlib import Path
here = Path(__file__).parent
args = []
for n, a in enumerate(sys.argv[1:]):
    head, eq, path = a.rpartition("=")
    # rustc deletes its own directory, with a list of exports or an object, after the link.
    if "/rustc" in path and Path(path).is_file():
        copy = here/f"{{n}}-{{Path(path).name}}"
        shutil.copy(path, copy)
        a = head+eq+str(copy)
    args.append(a)
(here/"args.json").write_text(json.dumps(args))
os.execvp("cc", ["cc", *sys.argv[1:]])
"""


def rust(c):
    """Each kind of shared library that Cargo builds. Their export lists are version scripts."""
    source, macro = c.file("words.rs", RUST), c.file("twice.rs", MACRO)
    user = c.compile("user", RUST_USER, "-O2", "-fPIE")
    for kind, path, level in (("cdylib", source, "-O"), ("dylib", source, "-Copt-level=0"), ("proc-macro", macro, "-O")):
        folder = c.where/kind
        folder.mkdir()
        (folder/"cc").write_text(RECORD)
        (folder/"cc").chmod(0o755)
        run("rustc", level, "--crate-type="+kind, path, f"-Clinker={folder/'cc'}", "-Clinker-features=-lld", "-Csave-temps",
            "-Cprefer-dynamic=no", "--out-dir", str(folder), timeout=300)
        args = json.loads((folder/"args.json").read_text())
        at = args.index("-o")
        driver = ["gcc", *args[:at], *args[at+2:]]
        outs = c.link(kind+".so", *driver, damage=kind == "cdylib")
        if kind == "dylib":
            for tag, out in outs.items():
                bad = bytearray(out.read_bytes())
                at, size = sections(bad)[".rustc"]
                bad[at+size//2] ^= 1
                (folder/"bad").write_bytes(bad)
                c.check(folder/"bad", (["--flavor=ld.lld"] if tag in ("lld", "bald") else [])+c.bench.argv(*driver, "-o", str(out)),
                        failure="changed contents of (.rustc)")
                c.damaged += 1
        if kind == "cdylib":
            for tag, out in outs.items():
                run("gcc", user, str(out), f"-Wl,-rpath,{c.where}", "-o", str(c.where/f"use-{tag}"))
                run(c.where/f"use-{tag}")


CASES = [versions, exports, copies, resolvers, wrapping, hooks, commons, binding, cxx, tracing, models, aliases, sections_, fields, nulls, limits, rust]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    parser.add_argument("--case", action="append", help="run only this case")
    parser.add_argument("--keep", type=Path, help="work in this new folder and leave the files")
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    tool = options.reference.resolve().with_name("LinkReferenceCompare")
    chosen = [f for f in CASES if not options.case or f.__name__.strip("_") in options.case]
    require(chosen, "no such case")

    with tempfile.TemporaryDirectory(prefix="link-contract-") as root, ThreadPoolExecutor(os.cpu_count()) as pool, \
            ThreadPoolExecutor(os.cpu_count()) as damages:
        def one(f):
            where = (options.keep or Path(root)).resolve()/f.__name__
            where.mkdir(parents=True)
            c = Case(bench, tool, where, options.clang, damages)
            try:
                f(c)
                require(not c.accepted, "accepted damage in "+", ".join(c.accepted))
            except AssertionError as e:
                e = str(e)
                return c, f"{f.__name__}: {e[:1000]} ... {e[-1000:]}" if len(e) > 2000 else f"{f.__name__}: {e}"
            return c, None
        done = list(pool.map(one, chosen))
    failed = [e for _, e in done if e]
    require(not failed, "\n\n".join(failed))
    print(f"compared {sum(c.files for c, _ in done)} files for {len(done)} features, and rejected {sum(c.damaged for c, _ in done)} damaged ones")


if __name__ == "__main__":
    main()
