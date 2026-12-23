#!/usr/bin/env python3
"""Build C++ and Rust programs with the reference as the compiler's linker.

The drivers `g++`, `clang++` and `rustc` call it themselves. Programs and
libraries must then behave as they do with GNU ld, LLD and Bald.
"""

import argparse
import concurrent.futures
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading

SOURCES = {
    "stream.cc": r"""
#include <algorithm>
#include <fstream>
#include <functional>
#include <future>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <typeinfo>
#include <unordered_map>
#include <vector>
struct Trace { const char *n; Trace(const char *n) : n(n) {} ~Trace() { std::cout << "~" << n << "\n"; } };
struct Base { virtual ~Base() {} virtual int f() const { return 1; } };
struct Left : virtual Base { int f() const override { return 2; } };
struct Right : virtual Base { };
struct Both : Left, Right { int f() const override { return 4; } };
struct Custom : std::runtime_error { int code; Custom(int c) : runtime_error("custom"), code(c) {} };
thread_local std::string local = "main";
thread_local int counter = 5, zero;
std::once_flag once;
static Trace global("global");
[[gnu::noinline]] void deep(int n) {
    Trace t("deep");
    if (n == 0) throw Custom(7);
    deep(n - 1);
}
[[gnu::noinline]] void quiet() noexcept(false) {
    try { deep(2); } catch (const std::logic_error &) { std::cout << "wrong\n"; }
}
int main(int argc, char **argv) {
    std::map<std::string, std::vector<int>> m;
    for (int i = 0; i < 9; i++) m[std::to_string(i % 3)].push_back(i);
    for (auto &[k, v] : m) std::cout << k << ":" << v.size() << ",";
    std::cout << std::setprecision(12) << 3.14159265358979 << std::hex << 255 << std::dec << std::endl;
    std::unordered_map<std::string, std::unique_ptr<Base>> u;
    u["a"] = std::make_unique<Both>();
    u["b"] = std::make_unique<Base>();
    std::cout << (dynamic_cast<Right *>(u["a"].get()) != nullptr) << (dynamic_cast<Right *>(u["b"].get()) == nullptr)
              << u["a"]->f() << typeid(*u["a"]).name() << "\n";
    try { m.at("none"); } catch (const std::out_of_range &e) { std::cout << "range " << e.what() << "\n"; }
    try { quiet(); } catch (const std::runtime_error &e) {
        std::cout << e.what() << dynamic_cast<const Custom &>(e).code << "\n";
    }
    try { try { throw 5; } catch (...) { std::throw_with_nested(Custom(9)); } }
    catch (const Custom &e) {
        try { std::rethrow_if_nested(e); } catch (int i) { std::cout << "nested " << i << e.code << "\n"; }
    }
    std::vector<std::thread> ts;
    std::mutex lock;
    int total = 0;
    for (int i = 0; i < 4; i++) ts.emplace_back([&, i] {
        std::call_once(once, [] { std::cout << "once\n"; });
        counter += i; zero += i; local += "x";
        std::lock_guard g(lock); total += counter + zero + local.size();
    });
    for (auto &t : ts) t.join();
    std::cout << total << local << counter << zero << "\n";
    auto f = std::async(std::launch::async, []() -> int { throw std::invalid_argument("async"); });
    try { f.get(); } catch (const std::invalid_argument &e) { std::cout << e.what() << "\n"; }
    std::cout << std::regex_replace(std::string("a1b22"), std::regex("[0-9]+"), "#") << "\n";
    std::ostringstream o; o << std::setw(6) << std::setfill('*') << 42; std::cout << o.str() << "\n";
    std::vector<std::string> w{"pear", "fig", "apple"}; std::sort(w.begin(), w.end());
    for (auto &x : w) std::cout << x << " ";
    int *p = new int[100]; p[99] = argc; std::cout << p[99] << "\n"; delete[] p;
    return 3;
}
""",
    # Two versions of one function, as in glibc, and a private name.
    "versions.c": r"""
int old_call(void) { return 1; }
int new_call(void) { return 2; }
__asm__(".symver old_call,call@V1");
__asm__(".symver new_call,call@@V2");
int first(void) { return 10; }
int second(void) { return first() + new_call(); }
int helper(void) { return 5; }
int data_v2 = 30;
""",
    "versions.map": """
V1 { global: first; call; local: *; };
V2 { global: second; call; data_*; } V1;
""",
    "calls.c": r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int call(void), old(void), first(void), second(void);
extern int data_v2;
__asm__(".symver old,call@V1");
int main(void) {
    void *h = dlopen("libversions.so.1", RTLD_NOW);
    int (*v1)(void) = (int (*)(void))dlvsym(h, "call", "V1");
    int (*v2)(void) = (int (*)(void))dlsym(h, "call");
    printf("%d %d %d %d %d %d %d %d\n", call(), old(), first(), second(), data_v2, v1(), v2(), dlsym(h, "helper") == 0);
    return 0;
}
""",
    # The program gives a plugin only the names in its dynamic list.
    "host.c": r"""
#include <dlfcn.h>
#include <stdio.h>
int offered(void) { return 4; }
int offered_too(void) { return 5; }
int kept(void) { return 6; }
int main(int argc, char **argv) {
    void *self = dlopen(0, RTLD_NOW), *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { puts(dlerror()); return 1; }
    int (*run)(void) = (int (*)(void))dlsym(h, "run");
    printf("%d %d %d\n", run(), dlsym(self, "offered_too") != 0, dlsym(self, "kept") == 0);
    return kept() - 6;
}
""",
    "host.list": "{ offered; offered_t*; };\n",
    # Its own list lets the program replace `open` but not `closed`.
    "plug.c": r"""
int offered(void);
int opened(void) { return 1; }
int closed(void) { return 2; }
int run(void) { return offered() * 100 + opened() * 10 + closed(); }
""",
    "plug.list": "{ opened; run; };\n",
    # Functions without code share an address with their neighbor. The
    # unwinder must still find the record of the real function.
    "empty.cc": r"""
#include <cstdio>
extern "C" void thrower();
asm(R"(
.text
before: .cfi_startproc
.cfi_endproc
.globl thrower
thrower: .cfi_startproc
  sub $24, %rsp
  .cfi_adjust_cfa_offset 24
  call raise
  add $24, %rsp
  .cfi_adjust_cfa_offset -24
  ret
.cfi_endproc
after: .cfi_startproc
  .cfi_def_cfa_offset 64
.cfi_endproc
)");
extern "C" __attribute__((used, visibility("hidden"))) void raise() { throw 6; }
int main() { try { thrower(); } catch (int n) { printf("caught %d\n", n); } }
""",
    # A library and program that share data, TLS, types and exceptions.
    "library.cc": r"""
#include <iostream>
#include <stdexcept>
#include "shared.h"
int Shape::made;
Shape::Shape() { made++; }
Shape::~Shape() {}
int Shape::area() const { return 0; }
int shared_data[4] = {1, 2, 3, 4};
extern int alias_data[4] __attribute__((weak, alias("shared_data")));
thread_local int shared_tls = 11;
static thread_local int own_tls = 21;
int *tls_address() { return &shared_tls; }
int next() { return ++own_tls; }
void fail(int n) { if (n > 0) fail(n - 1); throw Failure("library", n); }
int guarded(void (*f)()) { try { f(); } catch (const Failure &e) { return e.code; } return 0; }
int plain() { return 8; }
fn address_of_plain() { return &plain; }
int read_shared() { return shared_data[0] + alias_data[1]; }
extern "C" { static int fast() { return 77; } static int (*choose())() { return fast; }
int picked() __attribute__((ifunc("choose"))); }
__attribute__((weak)) int overridden() { return 1; }
int ask() { return overridden(); }
__attribute__((visibility("hidden"))) int hidden_value = 6;
int hidden() { return hidden_value; }
""",
    "shared.h": r"""
#include <stdexcept>
typedef int (*fn)();
struct Shape { static int made; Shape(); virtual ~Shape(); virtual int area() const; };
struct Failure : std::runtime_error { int code; Failure(const char *s, int c) : runtime_error(s), code(c) {} };
extern int shared_data[4], alias_data[4];
extern thread_local int shared_tls;
int *tls_address(); int next(); void fail(int); int guarded(void (*)()); int plain(); fn address_of_plain();
int read_shared(); extern "C" int picked(); int overridden(); int ask(); int hidden();
""",
    "user.cc": r"""
#include <iostream>
#include <thread>
#include <typeinfo>
#include "shared.h"
extern "C" int absent() __attribute__((weak));
extern "C" char __start_items[] __attribute__((weak)), __stop_items[] __attribute__((weak));
__attribute__((section("items"), used)) static int items[3] = {1, 2, 3};
struct Square : Shape { int area() const override { return 9; } };
int overridden() { return 2; }
extern "C" { static int here() { return 55; } static int (*pick())() { return here; }
int resolved() __attribute__((ifunc("pick"))); }
int (*volatile pointer)() = resolved;
fn table[] = {plain, resolved, picked};
int common_like;
__attribute__((constructor(200))) static void second() { common_like = common_like * 10 + 2; }
__attribute__((constructor(150))) static void first() { common_like = common_like * 10 + 1; }
int main() {
    Square s; Shape *b = &s;
    std::cout << b->area() << Shape::made << (typeid(*b) == typeid(Square)) << (dynamic_cast<Square *>(b) == &s) << "\n";
    shared_data[0] = 40; std::cout << read_shared() << alias_data[0] << "\n";
    shared_tls = 5;
    std::thread([] { std::cout << shared_tls << next() << (tls_address() == &shared_tls) << "\n"; }).join();
    std::cout << shared_tls << next() << (*tls_address()) << "\n";
    try { fail(3); } catch (const Failure &e) { std::cout << e.what() << e.code << "\n"; }
    std::cout << guarded([] { throw Failure("program", 31); }) << "\n";
    std::cout << (address_of_plain() == &plain) << (table[0] == plain) << plain() << picked() << table[2]() << "\n";
    std::cout << resolved() << pointer() << (pointer == resolved) << (table[1] == resolved) << "\n";
    std::cout << ask() << hidden() << (absent == nullptr) << common_like << (__stop_items - __start_items) << "\n";
}
""",
    "main.rs": r"""
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{mpsc, Arc, Mutex, OnceLock};
struct Loud(&'static str);
impl Drop for Loud { fn drop(&mut self) { println!("drop {}", self.0); } }
thread_local! { static COUNT: Cell<u32> = const { Cell::new(4) }; static NAMES: RefCell<Vec<String>> = RefCell::new(vec!["n".into()]); }
static ONCE: OnceLock<String> = OnceLock::new();
#[inline(never)] fn index(v: &[u32], i: usize) -> u32 { let _l = Loud("index"); v[i] }
#[derive(Debug)] struct Problem(i32);
impl std::fmt::Display for Problem { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, "problem {}", self.0) } }
impl std::error::Error for Problem {}
fn fallible(n: i32) -> Result<i32, Box<dyn std::error::Error>> { if n > 2 { Err(Box::new(Problem(n))) } else { Ok("12".parse::<i32>()? + n) } }
fn main() {
    let mut m = HashMap::new();
    for (i, w) in "one two three two one two".split(' ').enumerate() { m.entry(w.to_string()).or_insert_with(Vec::new).push(i); }
    println!("{:?}", m.iter().collect::<BTreeMap<_, _>>());
    println!("{}", (0..1000).map(|x| x % 7).collect::<HashSet<_>>().len());
    let caught = std::panic::catch_unwind(|| index(&[1, 2], std::env::args().count() + 4));
    println!("{}", caught.unwrap_err().downcast_ref::<String>().unwrap());
    let total = Arc::new(Mutex::new(0));
    let (tx, rx) = mpsc::channel();
    let hs: Vec<_> = (0..4).map(|i| { let (t, tx) = (total.clone(), tx.clone()); std::thread::spawn(move || {
        COUNT.with(|c| c.set(c.get() + i)); NAMES.with(|n| n.borrow_mut().push("t".into()));
        *t.lock().unwrap() += COUNT.get(); tx.send(i).unwrap(); ONCE.get_or_init(|| "once".into()); }) }).collect();
    for h in hs { h.join().unwrap(); }
    drop(tx);
    let mut got: Vec<_> = rx.iter().collect(); got.sort();
    println!("{:?} {} {} {:?} {:?}", got, total.lock().unwrap(), COUNT.get(), NAMES.with(|n| n.borrow().len()), ONCE.get());
    println!("{}", std::thread::spawn(|| { let _l = Loud("thread"); if true { panic!("thread {}", 1); } }).join().is_err());
    println!("{:?} {}", fallible(1).unwrap(), fallible(3).unwrap_err());
    println!("{:.3} {:e}", 2f64.sqrt(), 1234.5f32);
    std::process::exit(3);
}
""",
    "clib.rs": r"""
use std::collections::HashMap;
thread_local! { static CALLS: std::cell::Cell<i32> = const { std::cell::Cell::new(0) }; }
#[no_mangle] pub extern "C" fn rust_sum(n: i32) -> i32 {
    CALLS.set(CALLS.get() + 1);
    let m: HashMap<i32, i32> = (0..n).map(|x| (x, x * 2)).collect();
    m.values().sum::<i32>() + CALLS.get()
}
#[no_mangle] pub extern "C" fn rust_catch() -> i32 { std::panic::catch_unwind(|| panic!("inside")).is_err() as i32 }
""",
    "clib.c": r"""
#include <dlfcn.h>
#include <stdio.h>
int rust_sum(int); int rust_catch(void);
int main(int argc, char **argv) {
    printf("%d %d %d\n", rust_sum(10), rust_sum(3), rust_catch());
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) { puts(dlerror()); return 1; }
    int (*f)(int) = (int (*)(int))dlsym(h, "rust_sum");
    printf("%d %d\n", f == rust_sum, dlsym(h, "CALLS") == 0);
    return 0;
}
""",
    "dep.rs": r"""
use std::collections::HashMap;
pub trait Speak { fn speak(&self) -> String; }
pub struct Dog; impl Speak for Dog { fn speak(&self) -> String { "woof".into() } }
thread_local! { pub static DEPTH: std::cell::Cell<i32> = const { std::cell::Cell::new(2) }; }
pub fn tally(words: &[&str]) -> HashMap<String, usize> { let mut m = HashMap::new(); for w in words { *m.entry(w.to_string()).or_default() += 1; } m }
pub fn explode() -> ! { panic!("from dependency") }
""",
    "app.rs": r"""
use dep::Speak;
fn main() {
    let boxed: Box<dyn Speak> = Box::new(dep::Dog);
    dep::DEPTH.set(7);
    println!("{} {:?} {} {}", boxed.speak(), dep::tally(&["a", "b", "a"]).get("a"), dep::DEPTH.get(),
             std::thread::spawn(|| dep::DEPTH.get()).join().unwrap());
    println!("{:?}", std::panic::catch_unwind(|| dep::explode()).unwrap_err().downcast_ref::<&str>());
}
""",
    "mac.rs": r"""
extern crate proc_macro;
use proc_macro::TokenStream;
#[proc_macro] pub fn answer(_: TokenStream) -> TokenStream { let v: Vec<String> = vec!["40".into(), "2".into()]; v.join("+").parse().unwrap() }
""",
    "trace.rs": r"""
use std::backtrace::Backtrace;
#[inline(never)]
fn innermost() -> String { Backtrace::force_capture().to_string() }
#[inline(never)]
fn caller() -> String { let s = innermost(); std::hint::black_box(s) }
fn main() {
    let text = caller();
    // The trace needs the symbol table for names and debug sections for lines.
    for (name, line) in [("trace::innermost", "trace.rs:4:"), ("trace::caller", "trace.rs:6:"), ("trace::main", "trace.rs:8:")] {
        let at = text.find(name).expect(name);
        assert!(text[at..].lines().nth(1).is_some_and(|l| l.contains(line)), "{name}: {text}");
    }
    println!("traced");
}
""",
    "usemac.rs": 'fn main() { println!("{}", mac::answer!()); }\n',
}

LINKERS = {}
# The object files by the command that made them.
OBJECTS, LOCK = {}, threading.Lock()


def run(args, status=0, env=None):
    """Return the output of a command that must exit with this status."""
    result = subprocess.run([str(a) for a in args], capture_output=True, text=True, timeout=240,
                            env={**os.environ, **(env or {})})
    if result.returncode != status:
        raise AssertionError(f"{' '.join(map(str, args))}\nexited with {result.returncode}\n"
                             f"{result.stdout[-3000:]}{result.stderr[-3000:]}")
    return result.stdout


def tools(linker, flavor):
    """The arguments that make a C compiler call this linker by its usual name."""
    return [f"-B{LINKERS[linker]}/", f"-fuse-ld={flavor}"]


def compiled(command, source, root=Path()):
    """The object file of a C++ source, which a driver compiles once for all linkers.

    That takes over nine tenths of a build. A linker gets the same object from a driver that also compiles."""
    key = *map(str, command), str(source)
    with LOCK:
        mine = key not in OBJECTS
        if mine:
            OBJECTS[key] = concurrent.futures.Future(), root / f"{Path(source).stem}-{len(OBJECTS)}.o"
        done, path = OBJECTS[key]
    if mine:
        try:
            done.set_result(run([*command, "-c", source, "-o", path]))
        except BaseException as e:
            done.set_exception(e)
    done.result()
    return path


def rust(linker, flavor):
    # Naming a linker ourselves replaces the self-contained LLD that recent
    # compilers may choose. Clang and GCC both honour the search directory.
    return ["-Clinker=gcc"] + [f"-Clink-arg={a}" for a in tools(linker, flavor)]


def compare(name, build, start, linkers):
    """Build once per linker and require the same behaviour from each."""
    seen = {}
    for linker in linkers:
        where = Path(f"{name}-{linker}")
        where.mkdir()
        build(linker, where)
        seen[linker] = start(where)
    first = next(iter(seen.values()))
    for linker, output in seen.items():
        assert output == first and output, f"{name}: {linker} differs\n{seen}"
    return name


def audit(path):
    """Other tools must read the file without a complaint."""
    result = subprocess.run(["readelf", "-aW", path], capture_output=True, text=True)
    noise = [l for l in result.stderr.splitlines() if l.strip()]
    assert result.returncode == 0 and not noise, f"readelf {path}: {noise[:5]}"


def cases(clang):
    """Yield name, build, start and the linkers that support the link."""
    everyone = ["lean", "gnu", "lld", "bald"]

    def flavor(linker):
        return "lld" if linker in ("lld", "bald") else "bfd"

    # The driver and its arguments, then whether other linkers join in.
    streams = {
        "default": ["g++"],
        "optimized": ["g++", "-O2", "-pthread"],
        "fixed": ["g++", "-no-pie", "-fno-pie", "-O1"],
        "own-runtime": ["g++", "-static-libstdc++", "-static-libgcc"],
        "sections": ["g++", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections,--as-needed"],
        "now": ["g++", "-Wl,-z,now,-z,relro", "-fno-plt"],
        "lazy": ["g++", "-Wl,-z,lazy", "-rdynamic", "-g"],
        "descriptors": ["g++", "-mtls-dialect=gnu2", "-O2", "-fPIC"],
        "large": ["g++", "-mcmodel=large", "-fPIC"],
        "static-pie": ["g++", "-static-pie", "-O2"],
        "static": ["g++", "-static", "-O2"],
        "clang": [clang],
        "clang-fixed": [clang, "-no-pie", "-O2"],
        # Its frame descriptions have 8-byte addresses.
        "clang-large": [clang, "-mcmodel=large", "-O2"],
        "clang-large-static": [clang, "-mcmodel=large", "-fPIE", "-static-pie"],
    }
    for name, command in streams.items():
        def build(linker, where, command=command):
            run([*command, *tools(linker, flavor(linker)), compiled(command, "stream.cc"), "-o", where / "out"])
            if linker == "lean":
                audit(where / "out")
        others = everyone if name in ("default", "fixed") else ["lean", "gnu"]
        if name == "clang-large-static":
            # GNU ld refuses the 8-byte GOT offset of glibc's memcpy.
            others = ["lean", "lld", "bald"]
        yield f"stream-{name}", build, lambda w: run([w / "out"], 3), others

    def lldflavor(linker, where):
        run(["g++", *tools(linker, "lld"), compiled(["g++", "-O2"], "stream.cc"), "-O2", "-o", where / "out"])
        audit(where / "out")
    yield "stream-as-lld", lldflavor, lambda w: run([w / "out"], 3), ["lean", "lld"]

    # An old non-PIC program shares its library's data through copies.
    shares = {
        "pie": (["-fPIE"], ["-pie"], []),
        "copies": (["-fno-pie"], ["-no-pie"], []),
        "pic": (["-fPIC", "-O2"], ["-pie", "-Wl,-z,now"], ["-Wl,-z,now"]),
        "sysv": (["-fno-pie", "-O2"], ["-no-pie", "-Wl,--hash-style=sysv"], ["-Wl,--hash-style=sysv"]),
        "descriptors": (["-fPIC", "-mtls-dialect=gnu2"], [], ["-mtls-dialect=gnu2"]),
        "functions": (["-fPIC"], [], ["-Wl,-Bsymbolic-functions"]),
    }
    for name, (compile_, link, library) in shares.items():
        def build(linker, where, compile_=compile_, link=link, library=library):
            b = tools(linker, flavor(linker))
            run(["g++", "-shared", "-fPIC", *b, *library, "-Wl,-soname,libshared.so",
                 compiled(["g++", "-shared", "-fPIC", *library], "library.cc"), "-o", where / "libshared.so"])
            run(["g++", *compile_, *b, *link, compiled(["g++", *compile_, *link], "user.cc"), f"-L{where}", "-lshared", "-Wl,-rpath,$ORIGIN",
                 "-o", where / "out"])
            if linker == "lean":
                audit(where / "out")
                audit(where / "libshared.so")
        # GNU ld gives an IFUNC in a PIE two different addresses.
        yield f"shared-{name}", build, lambda w: run([w / "out"]), \
            {"pie": ["lean", "lld", "bald"], "copies": everyone}.get(name, ["lean", "gnu"])

    def versions(linker, where):
        b = tools(linker, flavor(linker))
        run(["gcc", "-shared", "-fPIC", *b, "versions.c", "-Wl,--version-script=versions.map",
             "-Wl,-soname,libversions.so.1", "-o", where / "libversions.so"])
        (where / "libversions.so.1").symlink_to("libversions.so")
        run(["gcc", *b, "calls.c", f"-L{where}", "-lversions", "-Wl,-rpath,$ORIGIN", "-o", where / "out"])
        if linker == "lean":
            audit(where / "libversions.so")
            audit(where / "out")
            seen = run(["readelf", "-VW", where / "libversions.so"])
            assert "Rev: 1  Flags: none  Index: 3  Cnt: 2  Name: V2" in seen and "Parent 1: V1" in seen, seen
            run(["gcc", *b, "-shared", "-fPIC", "calls.c", "-Wl,--no-undefined-version",
                 "-Wl,--version-script=versions.map", "-o", where / "bad.so"], 1)
    yield "versions", versions, lambda w: run([w / "out"]), everyone

    def lists(linker, where):
        b = tools(linker, flavor(linker))
        run(["gcc", *b, "host.c", "-Wl,--dynamic-list=host.list", "-o", where / "out"])
        run(["gcc", "-shared", "-fPIC", *b, "plug.c", "-Wl,--dynamic-list=plug.list", "-o", where / "plug.so"])
    yield "dynamic-list", lists, lambda w: run([w / "out", (w / "plug.so").absolute()]), everyone

    yield "empty-functions", lambda l, w: run(["g++", *tools(l, flavor(l)), "empty.cc", "-o", w / "out"]), \
        lambda w: run([w / "out"]), ["lean", "gnu", "bald"]

    programs = {
        "default": [], "optimized": ["-O"], "dynamic": ["-Cprefer-dynamic"],
        "fixed": ["-Crelocation-model=static"], "symbols": ["-g"], "stripped": ["-Cstrip=symbols"],
        "static-pie": ["-Ctarget-feature=+crt-static"],
        "static": ["-Ctarget-feature=+crt-static", "-Crelocation-model=static"],
    }
    library = run(["rustc", "--print", "target-libdir"]).strip()
    path = {"LD_LIBRARY_PATH": library}
    for name, options in programs.items():
        def build(linker, where, options=options):
            run(["rustc", "--edition=2021", *options, *rust(linker, flavor(linker)), "main.rs", "-o", where / "out"])
            if linker == "lean":
                audit(where / "out")
        yield f"rust-{name}", build, lambda w: run([w / "out"], 3, path), \
            everyone if name == "default" else ["lean", "gnu"]

    yield "rust-backtrace", lambda l, w: run(["rustc", "--edition=2021", "-g", *rust(l, flavor(l)), "trace.rs", "-o", w / "out"]), \
        lambda w: run([w / "out"]), everyone

    def rustlld(linker, where):
        run(["rustc", "--edition=2021", *rust(linker, "lld"), "main.rs", "-o", where / "out"])
        audit(where / "out")
    yield "rust-as-lld", rustlld, lambda w: run([w / "out"], 3), ["lean", "lld"]

    def clib(linker, where):
        run(["rustc", "--edition=2021", "--crate-type=cdylib", *rust(linker, flavor(linker)), "clib.rs", "-o", where / "libclib.so"])
        run(["gcc", *tools(linker, flavor(linker)), "clib.c", f"-L{where}", "-lclib", "-Wl,-rpath,$ORIGIN",
             "-o", where / "out"])
        if linker == "lean":
            audit(where / "libclib.so")
            audit(where / "out")
    yield "rust-cdylib", clib, lambda w: run([w / "out", (w / "libclib.so").absolute()]), everyone

    def archive(linker, where):
        run(["rustc", "--edition=2021", "--crate-type=staticlib", "clib.rs", "-o", where / "libclib.a"])
        # The C program looks up the Rust function in itself.
        run(["gcc", *tools(linker, flavor(linker)), "-rdynamic", "clib.c", where / "libclib.a", "-o", where / "out"])
        if linker == "lean":
            audit(where / "out")
    yield "rust-staticlib", archive, lambda w: run([w / "out"]), everyone

    for kind in ("dylib", "rlib"):
        def crates(linker, where, kind=kind):
            end = "so" if kind == "dylib" else "rlib"
            dynamic = ["-Cprefer-dynamic"] if kind == "dylib" else []
            run(["rustc", "--edition=2021", f"--crate-type={kind}", "--crate-name=dep", *dynamic, *rust(linker, flavor(linker)),
                 "dep.rs", "-o", where / f"libdep.{end}"])
            run(["rustc", "--edition=2021", *dynamic, *rust(linker, flavor(linker)), f"-L{where}",
                 f"--extern=dep={where / f'libdep.{end}'}", "app.rs", "-o", where / "out"])
        yield f"rust-{kind}", crates, \
            lambda w: run([w / "out"], env={"LD_LIBRARY_PATH": f"{w}:{library}"}), ["lean", "gnu"]

    def macro(linker, where):
        run(["rustc", "--edition=2021", "--crate-type=proc-macro", "--crate-name=mac", *rust(linker, flavor(linker)),
             "mac.rs", "-o", where / "libmac.so"])
        run(["rustc", "--edition=2021", *rust(linker, flavor(linker)), f"--extern=mac={where / 'libmac.so'}", "usemac.rs",
             "-o", where / "out"])
    yield "rust-proc-macro", macro, lambda w: run([w / "out"]), ["lean", "gnu"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--only", default="", help="run the cases whose names contain this text")
    parser.add_argument("--keep", type=Path, help="work in this directory and leave the files there")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    lld = next(filter(None, map(shutil.which, ("ld.lld", "ld.lld-22", "ld.lld-18"))), None)
    real = {"lean": args.reference.resolve(), "gnu": shutil.which("ld.bfd") or shutil.which("ld"),
            "lld": lld, "bald": args.bald.resolve()}
    if not all(real.values()):
        sys.exit(f"missing linker: {real}")
    clang = Path(args.clang)
    clang = str(clang.with_name(clang.name.replace("clang", "clang++", 1)))
    with tempfile.TemporaryDirectory(prefix="system-languages-") as temporary:
        root = args.keep.resolve() if args.keep else Path(temporary)
        root.mkdir(exist_ok=True)
        os.chdir(root)
        for name, path in real.items():
            tooldir = root / f"tools-{name}"
            tooldir.mkdir()
            for called in ("ld", "ld.bfd", "ld.lld"):
                (tooldir / called).symlink_to(path)
            LINKERS[name] = tooldir
        for name, text in SOURCES.items():
            Path(name).write_text(text)
        work = [w for w in cases(clang) if args.only in w[0]]
        if not work:
            sys.exit("no matching case")
        failed = 0
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            jobs = {pool.submit(compare, *w): w[0] for w in work}
            for job in concurrent.futures.as_completed(jobs):
                if error := job.exception():
                    failed += 1
                    print(f"FAILED {jobs[job]}: {error}", file=sys.stderr, flush=True)
        if failed:
            sys.exit(f"{failed} of {len(work)} builds failed")
        print(f"{len(work)} C, C++ and Rust builds behaved the same with every linker")


if __name__ == "__main__":
    main()
