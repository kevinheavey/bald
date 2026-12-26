"""Say which real links the claim about whole links covers.

Compiler drivers call a stand-in for the linker, which asks `LinkReferenceCoveredMain`
about the command, runs GNU ld and notes whether it accepted the link. The table shows the stages that each link
takes in the reference and which conditions of the claim fail.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_reference_tools import require

HOSTED = {
    "hello.c": "#include <stdio.h>\nint main(void) { puts(\"hello\"); return 0; }\n",
    "plain.c": "int table[4] = {1, 2, 3, 4};\nint main(int n, char **v) { return table[n % 4]; }\n",
    "throw.cc": "#include <iostream>\n#include <stdexcept>\nint main() { try { throw std::runtime_error(\"x\"); }"
                " catch (std::exception &e) { std::cout << e.what() << std::endl; } }\n",
    "main.rs": "fn main() { println!(\"{}\", std::env::args().count()); }\n",
    "library.c": "#include <stdio.h>\nint shown = 3;\nint show(void) { return printf(\"%d\", shown); }\n",
    "library.rs": "#[no_mangle] pub extern \"C\" fn twice(n: i32) -> i32 { println!(\"{n}\"); 2*n }\n",
}
START = "void _start(void) { __asm__ volatile(\"syscall\" :: \"a\"(60), \"D\"(work(3))); __builtin_unreachable(); }\n"
FREE = {
    "one.c": "static int work(int n) { return n+4; }\n" + START,
    "data.c": "extern int near; int far[9] = {1, 2}; static int zero[5]; int near = 2; const char *volatile text = \"abc\";\n"
              "__attribute__((noinline)) static int work(int n) { zero[n] = near; return far[n % 2]+zero[n]+text[1]; }\n" + START,
    "thread.c": "static _Thread_local int mine = 5;\n__attribute__((noinline)) static int work(int n) { return n ? 7 : mine; }\n" + START,
    "two.c": "extern int near; int work(int);\n" + START,
    "more.c": "int near = 2; __attribute__((noinline)) int work(int n) { return near+n; }\n",
    "ends.c": "extern char _end[], __bss_start[]; extern int near; int work(int);\n"
              "static long size(void) { return _end-__bss_start; }\n" + START.replace("work(3)", "work(3)+(int)size()"),
    "spare.c": "int unused(int n) { return n; }\n",
    "free.rs": "#![no_std]\n#![no_main]\n#[panic_handler] fn stop(_: &core::panic::PanicInfo) -> ! { loop {} }\n"
               "#[no_mangle] pub extern \"C\" fn _start() -> ! { unsafe { core::arch::asm!(\"syscall\", in(\"rax\") 60, in(\"rdi\") 7) }; loop {} }\n",
}
# Programs that use more of the languages' libraries.
LARGER = {
    "wide.c": "#include <math.h>\n#include <pthread.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <time.h>\n"
              "static _Thread_local int seen; static pthread_once_t once = PTHREAD_ONCE_INIT;\n"
              "__attribute__((weak)) int optional(void); __attribute__((constructor)) static void early(void) { seen = 1; }\n"
              "static void first(void) { seen++; } static int order(const void *a, const void *b) { return *(const int *)a-*(const int *)b; }\n"
              "static void *run(void *p) { pthread_once(&once, first); seen += *(int *)p; return p; }\n"
              "int main(int n, char **v) { pthread_t t; int all[3] = {3, n, 2}; pthread_create(&t, 0, run, &n); pthread_join(t, 0);\n"
              "  qsort(all, 3, sizeof *all, order); if (optional) optional(); char text[64]; time_t now = time(0);\n"
              "  strftime(text, sizeof text, \"%F\", gmtime(&now)); return printf(\"%s %g %d\", text, sin(n)+pow(n, 0.5), all[0]+seen) < 0; }\n",
    "wide.cc": "#include <algorithm>\n#include <filesystem>\n#include <future>\n#include <iostream>\n#include <map>\n#include <memory>\n#include <regex>\n"
               "#include <sstream>\n#include <variant>\n#include <vector>\n"
               "struct Base { virtual ~Base() = default; virtual int value() const = 0; }; template <int N> struct Is : virtual Base { int value() const override { return N; } };\n"
               "struct Both : Is<3> { int value() const override { return Is<3>::value()+1; } }; inline std::map<std::string, int> table{{\"a\", 1}};\n"
               "thread_local std::string mine = \"thread\"; static std::vector<std::unique_ptr<Base>> all;\n"
               "int main() { all.push_back(std::make_unique<Is<2>>()); all.push_back(std::make_unique<Both>()); std::variant<int, std::string> v = \"x\";\n"
               "  auto f = std::async(std::launch::async, [] { mine += \"!\"; return mine.size(); }); std::ostringstream out;\n"
               "  for (auto &p : all) out << p->value() << (dynamic_cast<Both *>(p.get()) != nullptr); std::regex r(\"[0-9]+\");\n"
               "  try { std::get<int>(v); } catch (const std::bad_variant_access &e) { std::cout << e.what() << std::regex_match(out.str(), r) << f.get() << table[\"a\"]; }\n"
               "  std::cout << std::filesystem::path(\"/a/b\").filename() << std::endl; }\n",
    "wide.rs": "use std::{collections::HashMap, fmt::Write, io::Read, net::TcpListener, process::Command, sync::{mpsc, Arc, Mutex}, thread};\n"
               "thread_local!(static MINE: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) });\n"
               "trait Shape { fn area(&self) -> f64; } struct Square(f64); impl Shape for Square { fn area(&self) -> f64 { self.0.powi(2) } }\n"
               "impl Drop for Square { fn drop(&mut self) { println!(\"drop {}\", self.0); } }\n"
               "fn main() { let all: Arc<Mutex<HashMap<String, Box<dyn Shape + Send>>>> = Arc::default(); let (send, receive) = mpsc::channel();\n"
               "  for i in 0..3 { let (all, send) = (all.clone(), send.clone()); thread::spawn(move || { MINE.with(|m| m.borrow_mut().push(i));\n"
               "    all.lock().unwrap().insert(format!(\"{i}\"), Box::new(Square(i as f64))); send.send(i).unwrap(); }); }\n"
               "  let mut text = String::new(); for i in receive.iter().take(3) { write!(text, \"{i}\").unwrap(); }\n"
               "  let caught = std::panic::catch_unwind(|| { let v: Vec<i32> = vec![]; v[text.len()] }); println!(\"{:?} {}\", caught.is_err(), all.lock().unwrap()[\"2\"].area());\n"
               "  let _ = (TcpListener::bind(\"127.0.0.1:0\"), Command::new(\"true\").status(), std::fs::File::open(\"/dev/null\").map(|mut f| f.read(&mut [0; 4]))); }\n",
    "macro.rs": "extern crate proc_macro;\n#[proc_macro] pub fn same(x: proc_macro::TokenStream) -> proc_macro::TokenStream { x }\n",
    "go/go.mod": "module example\n\ngo 1.21\n",
    "go/main.go": "package main\n\n// #include <stdio.h>\n// #include <stdlib.h>\n// static int twice(int n) { return 2*n; }\nimport \"C\"\n\n"
                  "import (\n\t\"fmt\"\n\t\"net\"\n\t\"os/user\"\n)\n\n"
                  "func main() {\n\tu, _ := user.Current()\n\ta, _ := net.LookupHost(\"localhost\")\n\tfmt.Println(C.twice(21), u.Uid, a)\n}\n",
}
# A shared library and a program that uses all that it exports, with the features that need rules of their own in a dynamic link.
SHARED = {
    "api.h": "#ifdef __cplusplus\nextern \"C\" {\n#endif\n#define API __attribute__((visibility(\"default\")))\n"
             "API extern int shared_count; API extern __thread int shared_thread; API extern const char *const shared_text[2];\n"
             "API int twice(int); API int chosen(int); API int old(int); API __attribute__((weak)) int maybe(int); API int apply(int (*)(int), int);\n"
             "#ifdef __cplusplus\n}\n#endif\n",
    "api.c": "#include \"api.h\"\n#include <stdio.h>\n#include <stdlib.h>\nint shared_count = 1; __thread int shared_thread = 7; const char *const shared_text[2] = {\"a\", \"b\"};\n"
             "static __thread int hidden_thread; __attribute__((visibility(\"protected\"))) int guarded = 4; static int plain(int n) { return n+1; } static int other(int n) { return n+2; }\n"
             "static int (*pick(void))(int) { return shared_text[0] ? plain : other; } int chosen(int) __attribute__((ifunc(\"pick\")));\n"
             "__attribute__((constructor)) static void enter(void) { shared_count++; } __attribute__((destructor)) static void leave(void) { fflush(stdout); }\n"
             "int twice(int n) { return 2*n+hidden_thread+guarded; } int old(int n) { return abs(n)+(maybe ? maybe(n) : 0); }\n"
             "int apply(int (*f)(int), int n) { hidden_thread = n; return f(n)+f(shared_thread); }\n",
    "versions.c": "__asm__(\".symver old_1,old@API_1\"); __asm__(\".symver old_2,old@@API_2\"); int old_1(int n) { return n; } int old_2(int n) { return -n; }\n"
                  "int added(void) { return old_1(1)+old_2(2); } int inner(void) { return 9; }\n",
    "versions.map": "API_1 { global: old; local: *; };\nAPI_2 { global: added; } API_1;\n",
    "api.map": "API_1 { global: shared_*; twice; chosen; old; maybe; apply; local: *; };\n",
    "api.cc": "#include <memory>\n#include <stdexcept>\n#include <string>\nstruct Shape { virtual ~Shape(); virtual std::string name() const; static int made; }; struct Failure : std::runtime_error { using runtime_error::runtime_error; };\n"
              "template <class T> struct Holder { static inline T kept{}; }; thread_local std::string last; int Shape::made = 0;\n"
              "Shape::~Shape() { made--; } std::string Shape::name() const { return last+Holder<std::string>::kept; }\n"
              "std::shared_ptr<Shape> make(bool fail) { if (fail) throw Failure(\"no shape\"); Shape::made++; last = \"shape\"; return std::make_shared<Shape>(); }\n",
    "cxx.map": "API { global: extern \"C++\" { make*; Shape::*; typeinfo*; vtable*; }; local: *; };\n",
    "user.c": "#include \"api.h\"\n#include <math.h>\n#include <stdio.h>\nint maybe(int n) { return 5*n; } static int (*const kept[2])(int) = {twice, chosen};\n"
              "int main(int n, char **v) { shared_thread += n; shared_count++; for (int i = 0; i < 2; i++) n += kept[i](n)+apply(chosen, i);\n"
              "  return printf(\"%s %d %d %g\\n\", shared_text[1], old(n), shared_count, sqrt(n)) < 0; }\n",
    "user.cc": "#include <iostream>\n#include <memory>\n#include <stdexcept>\n#include <string>\nstruct Shape { virtual ~Shape(); virtual std::string name() const; static int made; }; std::shared_ptr<Shape> make(bool);\n"
               "struct Own : Shape { std::string name() const override { return \"own\"; } }; thread_local std::unique_ptr<Shape> mine;\n"
               "int main() { mine = std::make_unique<Own>(); auto s = make(false); std::cout << s->name() << mine->name() << Shape::made << dynamic_cast<Own *>(s.get());\n"
               "  try { make(true); } catch (const std::runtime_error &e) { std::cout << e.what() << std::endl; } }\n",
    "pythonish.c": "#include <stdlib.h>\nextern int host_call(const char *, ...) __attribute__((weak)); extern int host_must(int); __attribute__((visibility(\"default\"))) void *module_init(void) {\n"
                   "  host_must(3); return malloc(host_call ? host_call(\"x\") : 1); }\n",
    "names.txt": "{ shared_count; twice; };\n",
    "kept.txt": "twice\nchosen\n",
    "user.rs": "#[link(name = \"api\")] extern \"C\" { fn twice(n: i32) -> i32; static shared_count: i32; }\n#[no_mangle] pub extern \"C\" fn maybe(n: i32) -> i32 { n }\n"
               "fn main() { println!(\"{} {}\", unsafe { twice(4) }, unsafe { shared_count }); }\n",
}
# Small projects for build systems that choose the options themselves.
PROJECTS = {
    "cmake/CMakeLists.txt": "cmake_minimum_required(VERSION 3.16)\nproject(sample VERSION 1.2.3 LANGUAGES C CXX)\ninclude_directories(${CMAKE_SOURCE_DIR}/..)\n"
                            "add_library(api SHARED ../api.c)\nset_target_properties(api PROPERTIES VERSION 1.2.3 SOVERSION 1 LINK_FLAGS \"-Wl,--version-script=${CMAKE_SOURCE_DIR}/../api.map\")\n"
                            "add_library(cxx SHARED ../api.cc)\nadd_library(core STATIC ../library.c)\nadd_library(plugin MODULE ../pythonish.c)\nadd_executable(user ../user.c)\ntarget_link_libraries(user PRIVATE api m)\n"
                            "add_executable(usercxx ../user.cc)\ntarget_link_libraries(usercxx PRIVATE cxx core)\nset_target_properties(usercxx PROPERTIES ENABLE_EXPORTS ON POSITION_INDEPENDENT_CODE ON INSTALL_RPATH \"$ORIGIN/../lib\")\n"
                            "find_package(Threads REQUIRED)\nadd_executable(threads ../wide.cc)\nset_target_properties(threads PROPERTIES CXX_STANDARD 17)\ntarget_link_libraries(threads PRIVATE Threads::Threads ${CMAKE_DL_LIBS})\n",
    "cargo/Cargo.toml": "[workspace]\n[package]\nname = \"sample\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[lib]\ncrate-type = [\"rlib\", \"cdylib\"]\n[profile.release]\ndebug = 1\nlto = \"thin\"\n",
    "cargo/build.rs": "fn main() { println!(\"cargo:rustc-link-arg-bins=-Wl,-rpath,$ORIGIN\"); }\n",
    "cargo/src/lib.rs": "#[no_mangle] pub extern \"C\" fn twice(n: i32) -> i32 { std::panic::catch_unwind(|| 2*n).unwrap_or(0) }\n#[test] fn right() { assert_eq!(twice(2), 4); }\n",
    "cargo/src/main.rs": "fn main() { println!(\"{}\", sample::twice(3)); }\n",
}
MODES = {
    "default": [], "-no-pie": ["-no-pie"], "-pie": ["-pie"], "-static": ["-static"], "-static-pie": ["-static-pie"], "-shared": ["-shared", "-fPIC"],
}


# Why a link can be outside of the claim or get an error from the reference, in the order of how much there is to gain in real commands.
# Remove a line when the claim takes such links.
KNOWN = {
    "LLD mode": "the claim is about GNU ld's rules",
    "unshared ": "an option that the claim leaves out",
    "patterns for C++ names": 'extern "C++" in a version script: nothing is proved about the text for a C++ name',
    "another machine or a script": "an address for a section, which counts as a script",
    "shared library in a static link": "--no-dynamic-linker and a shared library",
    "needs link-time compilation": "-flto without machine code beside it",
}
# Stands for the linker that rustc takes if nobody says otherwise, which is LLD.
DEFAULT = "(default linker)"


def commands():
    """A name, whether it needs a C library, the kind of output and a compiler command."""
    for cc in ("gcc", "clang"):
        for mode, flags in MODES.items():
            sources = ["library.c"] if mode == "-shared" else ["hello.c", "plain.c"]
            for source in sources:
                for more in ([], ["-O2", "-g", "-ffunction-sections", "-Wl,--gc-sections"]):
                    yield "C library", mode, [cc, *flags, *more, source]
            cxx = {"gcc": "g++", "clang": "clang++"}[cc]
            yield "C library", mode, [cxx, *flags, "throw.cc" if mode != "-shared" else "library.c"]
            own = ["more.c"] if mode == "-shared" else None
            for sources in [own] if own else [["one.c"], ["data.c"], ["thread.c"], ["two.c", "more.c"]]:
                for more in ([], ["-O2", "-ffunction-sections", "-Wl,--gc-sections"], ["-O1", "-g"], ["-fPIC"],
                             ["-Wl,--build-id=none", "-fno-asynchronous-unwind-tables"]):
                    yield "freestanding", mode, [cc, "-nostdlib", *flags, *more, *sources]
            for more in ([], ["-O2", "-ffunction-sections", "-Wl,--gc-sections"], ["-Wl,--build-id=none"]) if not own else ():
                for libraries in (["libfree.a"], ["libspare.a", "libfree.a"], ["libfree.a", "libspare.a"], ["libthin.a"], ["-Wl,--start-group", "libspare.a", "libfree.a", "-Wl,--end-group"],
                                  ["-Wl,--whole-archive", "libfree.a", "-Wl,--no-whole-archive"], ["libfree.a", "spare.c"], ["libspare.a", "more.c"]):
                    for source in ("two.c", "ends.c"):
                        yield "freestanding, archives", mode, [cc, "-nostdlib", *flags, *more, source, *libraries]
    rust = ["rustc", "-Clinker-features=-lld"]
    for name, flags in {
        "default": [], "-no-pie": ["-Crelocation-model=static"], "-static": ["-Ctarget-feature=+crt-static", "-Crelocation-model=static"],
        "-static-pie": ["-Ctarget-feature=+crt-static"],
    }.items():
        for more in ([], ["-O"]):
            yield "C library", name, [*rust, *flags, *more, "main.rs"]
        yield "freestanding", name, [*rust, *flags, "-Cpanic=abort", "-Clink-arg=-nostdlib", "free.rs"]
    yield "C library", "-shared", [*rust, "--crate-type=cdylib", "library.rs"]
    yield "C library", "-shared", [*rust, "--crate-type=dylib", "library.rs"]


def larger():
    """The same for bigger programs, other libraries and more languages. A command without a compiler is left out."""
    for cc, cxx in (("gcc", "g++"), ("clang", "clang++")):
        for mode, flags in MODES.items():
            if mode == "-shared":
                continue
            for more in ([], ["-O2", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections", "-Wl,--as-needed"], ["-g", "-Wl,-z,now", "-Wl,-z,relro", "-rdynamic"]):
                yield "larger C", mode, [cc, *flags, *more, "-pthread", "wide.c", "-lm"]
                yield "larger C++", mode, [cxx, "-std=c++17", *flags, *more, "-pthread", "wide.cc"]
        for more in (["-fsanitize=undefined"], ["-fsanitize=address"], ["-fsanitize=thread"], ["-fopenmp"], ["--coverage"], ["-pg"], ["-static-libgcc", "-static-libstdc++"],
                     ["-Wl,-Bsymbolic", "-Wl,--hash-style=both"], ["-Wl,--start-group", "-Wl,--end-group"], ["-Wl,--export-dynamic", "-Wl,--no-as-needed", "-ldl"]):
            yield "larger C++", "default", [cxx, "-std=c++17", *more, "-pthread", "wide.cc"]
    rust = ["rustc", "-Clinker-features=-lld"]
    for name, flags in {"default": [], "-no-pie": ["-Crelocation-model=static"], "-static-pie": ["-Ctarget-feature=+crt-static"],
                        "-static": ["-Ctarget-feature=+crt-static", "-Crelocation-model=static"]}.items():
        for more in ([], ["-O", "-Cstrip=symbols"], ["-O", "-Cpanic=abort", "-Ccodegen-units=1"], ["-g"], ["--test"]):
            yield "larger Rust", name, [*rust, *flags, *more, "wide.rs"]
    yield "larger Rust", "default", [*rust, "-Cprefer-dynamic", "wide.rs"]
    yield "larger Rust", "-shared", [*rust, "--crate-type=proc-macro", "macro.rs"]
    for flags in ([], ["-static"], ["-O2", "-Wl,--gc-sections"]):
        yield "musl", "-static" if flags == ["-static"] else "default", ["musl-gcc", *flags, "hello.c"]
        yield "musl", "-static" if flags == ["-static"] else "default", ["musl-gcc", *flags, "-pthread", "wide.c", "-lm"]
    for name, flags in {"default": [], "-pie": ["-buildmode=pie"], "-shared": ["-buildmode=c-shared"], "-static": ["-ldflags=-linkmode=external -extldflags=-static"]}.items():
        yield "Go", name, ["go", "build", *flags, "go"]


def dynamic():
    """Programs and shared libraries as compilers, distributions and build systems link them."""
    # What a distribution or a build system adds to each link.
    habits = {
        "plain": [],
        "Debian": ["-g", "-O2", "-flto=auto", "-ffat-lto-objects", "-Wl,-Bsymbolic-functions", "-Wl,-z,relro", "-Wl,-z,now"],
        "Debian without LTO": ["-g", "-O2", "-fstack-protector-strong", "-Wl,-Bsymbolic-functions", "-Wl,-z,relro", "-Wl,-z,now"],
        "Fedora": ["-O2", "-g", "-Wl,-z,relro", "-Wl,--as-needed", "-Wl,-z,pack-relative-relocs", "-Wl,-z,now", "-Wl,--build-id=sha1"],
        "Arch": ["-O2", "-Wl,-O1", "-Wl,--sort-common", "-Wl,--as-needed", "-Wl,-z,relro", "-Wl,-z,now", "-Wl,-z,pack-relative-relocs"],
        "openSUSE": ["-O2", "-g", "-Wl,--as-needed", "-Wl,--no-undefined", "-Wl,-z,now"],
        "Nix": ["-O2", "-Wl,-rpath,/nix/store/lib", "-Wl,-z,relro", "-Wl,-z,now", "-Wl,-z,noexecstack"],
        "Meson": ["-O3", "-Wl,--as-needed", "-Wl,--no-undefined", "-Wl,-O1", "-Wl,--start-group", "-lm", "-Wl,--end-group", "-Wl,-rpath,$ORIGIN/", "-Wl,-rpath-link,."],
        "sections": ["-O2", "-ffunction-sections", "-fdata-sections", "-Wl,--gc-sections", "-Wl,-s"],
        "lazy": ["-Wl,-z,lazy", "-Wl,-z,norelro", "-Wl,--hash-style=both", "-Wl,--disable-new-dtags", "-Wl,-rpath,/opt/lib"],
        "split": ["-g", "-gsplit-dwarf", "-gz", "-Wl,--compress-debug-sections=zlib"],
        "map": ["-Wl,-Map=any.map", "-Wl,--warn-common", "-Wl,--fatal-warnings", "-Wl,-z,separate-code", "-Wl,--no-copy-dt-needed-entries"],
    }
    shared = {
        "plain": [], "soname": ["-Wl,-soname,libapi.so.1"], "defs": ["-Wl,-z,defs", "-Wl,--no-allow-shlib-undefined"], "symbolic": ["-Wl,-Bsymbolic"], "init": ["-Wl,-z,nodelete", "-Wl,-z,initfirst"],
        "TLS descriptors": ["-mtls-dialect=gnu2"], "hidden": ["-fvisibility=hidden", "-Wl,--exclude-libs,ALL"],
    }
    for cc, cxx in (("gcc", "g++"), ("clang", "clang++")):
        for name, habit in habits.items():
            if cc == "clang" and "-flto=auto" in habit:
                continue
            # A library that calls its program leaves a name undefined, so not all of these can link.
            more = [x for x in habit if x != "-Wl,--no-undefined"]
            for how, extra in shared.items():
                if how != "plain" and name not in ("plain", "Debian without LTO", "Arch") or cc == "clang" and how == "TLS descriptors":
                    continue
                yield "library", "-shared", [cc, "-shared", "-fPIC", *more, *extra, "api.c"]
                yield "library", "-shared", [cxx, "-shared", "-fPIC", *more, *extra, "api.cc"]
            yield "library with versions", "-shared", [cc, "-shared", "-fPIC", *more, "-Wl,--version-script=api.map", "api.c"]
            yield "library with versions", "-shared", [cc, "-shared", "-fPIC", *more, "-Wl,-soname", "-Wl,libv.so.2", "-Wl,-version-script", "-Wl,versions.map", "versions.c"]
            yield "library with versions", "-shared", [cxx, "-shared", "-fPIC", *more, "-Wl,--version-script,cxx.map", "api.cc"]
            yield "module", "-shared", [cc, "-shared", "-fPIC", *more, "pythonish.c"]
            for mode in ("default", "-no-pie", "-pie"):
                yield "program", mode, [cc, *MODES[mode], *habit, "user.c", "-L.", "-lapi", "-lm"]
                yield "program", mode, [cxx, *MODES[mode], *habit, "user.cc", "-L.", "-Wl,-rpath,.", "libcxx.so"]
            if name in ("plain", "Fedora"):
                yield "program", "default", [cxx, "-std=c++17", *habit, "-pthread", "wide.cc"]
        # Options that some projects pass.
        for more in (["-Wl,--dynamic-list=names.txt"], ["-rdynamic"], ["-Wl,--export-dynamic-symbol=maybe"], ["-Wl,--wrap=twice", "-Wl,--defsym=__wrap_twice=maybe"], ["-Wl,-u,twice"], ["-Wl,-e,main"],
                     ["-Wl,--unresolved-symbols=ignore-in-shared-libs"], ["-Wl,--allow-shlib-undefined"], ["-Wl,-z,muldefs"], ["-Wl,--allow-multiple-definition"], ["-Wl,-z,max-page-size=65536"], ["-Wl,-z,common-page-size=4096"],
                     ["-Wl,-z,noseparate-code"], ["-Wl,-z,stack-size=1048576"], ["-Wl,-z,ibt", "-Wl,-z,shstk"], ["-Wl,-z,cet-report=warning"], ["-Wl,-z,nocopyreloc"], ["-fPIE", "-mcmodel=large"], ["-Wl,-z,text"], ["-Wl,-z,origin"],
                     ["-Wl,--no-dynamic-linker"], ["-Wl,-I/lib64/ld-linux-x86-64.so.2"], ["-Wl,-z,execstack"], ["-Wl,-S"], ["-Wl,-x"], ["-Wl,-X"], ["-Wl,-q"], ["-Wl,-t"], ["-Wl,--cref", "-Wl,-Map=/dev/null"], ["-Wl,--print-memory-usage"],
                     ["-Wl,--sort-section=alignment"], ["-Wl,--print-gc-sections", "-Wl,--gc-sections"], ["-Wl,--stats"], ["-Wl,--verbose"], ["-Wl,-Ttext-segment=0x10000000", "-no-pie"], ["-Wl,-Ttext=0x10000000", "-no-pie"], ["-Wl,--package-metadata={\"type\":\"deb\"}"],
                     ["-Wl,--copy-dt-needed-entries"], ["-Wl,--no-undefined-version"], ["-Wl,--error-unresolved-symbols"], ["-Wl,--no-warn-rwx-segments"], ["-Wl,--no-warn-execstack"], ["-Wl,-no-keep-memory"], ["-Wl,--no-relax"], ["-Wl,-Bstatic", "-Wl,-Bdynamic"],
                     ["-Wl,-l:libapi.so"], ["-Wl,-init,twice", "-Wl,-fini,twice"], ["-Wl,--build-id=none"], ["-Wl,--build-id=0x1234"], ["-Wl,--build-id=md5"], ["-fuse-ld=bfd"], ["-fuse-ld=lld"], ["-flto"], ["-mno-direct-extern-access"]):
            if cc == "clang" and more[0] in ("-flto", "-mno-direct-extern-access"):
                continue
            if more[0] == "-Wl,-z,nocopyreloc":
                yield "program, one option", "-pie", [cc, *more, "-fPIC", "user.c", "-L.", "-lapi", "-lm"]
            else:
                yield "program, one option", "default", [cc, *more, "user.c", "-L.", "-lapi", "-lm"]
        # libtool joins helper libraries, and hides names with a script that it writes.
        yield "library", "-shared", [cc, "-shared", "-fPIC", "-DPIC", "library.c", "-Wl,--whole-archive", "libspare.a", "-Wl,--no-whole-archive", "-O2", "-Wl,-soname", "-Wl,libx.so.1"]
        yield "library", "-shared", [cc, "-shared", "-fPIC", "-DPIC", "api.c", "-O2", "-Wl,-soname", "-Wl,libx.so.1", "-Wl,-retain-symbols-file", "-Wl,kept.txt"]
        yield "library", "-shared", [cc, "-shared", "-fPIC", "-nostartfiles", "api.c"]
    rust = ["rustc", "-Clinker-features=-lld"]
    for more in ([], ["-O"], ["-O", "-Clto=fat"], ["-Cprefer-dynamic"], ["-Crelro-level=off"], ["-Crelro-level=partial"], ["-Cstrip=debuginfo", "-g"], ["-Csplit-debuginfo=packed", "-g"], ["-Clink-dead-code"],
                 ["-Cforce-frame-pointers", "-Ctarget-cpu=x86-64-v3"], ["-Clink-arg=-Wl,--as-needed", "-Clink-arg=-Wl,-z,pack-relative-relocs"], ["-Clink-arg=-Wl,--export-dynamic"], ["-Crpath"]):
        yield "Rust", "default", [*rust, *more, "main.rs"]
        yield "Rust", "default", [*rust, *more, "wide.rs"]
        yield "Rust", "default", [*rust, "-L.", *more, "user.rs"]
        if "-Cprefer-dynamic" not in more:
            yield "Rust", "-shared", [*rust, "--crate-type=cdylib", *more, "library.rs"]
        if "-Clto=fat" not in more:
            yield "Rust", "-shared", [*rust, "--crate-type=dylib", *more, "library.rs"]
            yield "Rust", "-shared", [*rust, "--crate-type=proc-macro", *more, "macro.rs"]
    yield "Rust with its default linker", "default", ["rustc", DEFAULT, "main.rs"]
    yield "Rust with its default linker", "-shared", ["rustc", DEFAULT, "--crate-type=cdylib", "library.rs"]
    for generator in ("Ninja", "Unix Makefiles"):
        for build in ("Debug", "Release", "RelWithDebInfo", "MinSizeRel"):
            for cc in ("gcc", "clang"):
                yield "CMake", "any", ["cmake", generator, build, cc]
    for more in ([], ["--release"], ["--tests"]):
        yield "Cargo", "any", ["cargo", *more]


def build(command, root, folder, prefix, env):
    """The command that a build system runs for a sample, after one that prepares it."""
    kind, *options = command
    if kind == "go":
        env.update(CGO_ENABLED="1", GOFLAGS="-mod=mod", GOCACHE=str(folder/"cache"), CC=f"gcc {prefix}")
        return None, ["go", *options[:-1], "-o", folder/"out", "."], root/"go"
    if kind == "cargo":
        env.update(CARGO_TARGET_DIR=str(folder/"target"), RUSTFLAGS=f"-Clinker-features=-lld -Clink-arg={prefix}")
        return None, ["cargo", "build", "--offline", *options], root/"cargo"
    generator, build_type, cc = options
    cxx = {"gcc": "g++", "clang": "clang++"}[cc]
    return (["cmake", "-G", generator, f"-DCMAKE_BUILD_TYPE={build_type}", f"-DCMAKE_C_COMPILER={cc}", f"-DCMAKE_CXX_COMPILER={cxx}", f"-DCMAKE_C_FLAGS={prefix}", f"-DCMAKE_CXX_FLAGS={prefix}",
             "-S", root/"cmake", "-B", folder/"build"], ["cmake", "--build", folder/"build"], root)


def survey(job):
    """The answers about the links of one command, which is run in a directory of its own."""
    root, number, (kind, mode, command) = job
    folder = root/f"link{number}"
    folder.mkdir()
    log = folder/"log"
    prefix = f"-B{root/'tools'}"
    env = {**os.environ, "SURVEY_LOG": str(log)}
    several = command[0] in ("go", "cargo", "cmake")
    if several:
        first, full, where = build(command, root, folder, prefix, env)
        if first:
            p = subprocess.run(first, cwd=where, capture_output=True, text=True, env=env)
            require(p.returncode == 0, (first, p.stdout, p.stderr))
    elif command[:2] == ["rustc", DEFAULT]:
        # rustc puts the folder of its own LLD in front of a folder that its command names, so the C compiler has to name ours.
        full, where = ["rustc", f"-Clinker={root/'tools'/'cc'}", *command[2:-1], "-o", folder/"out", command[-1]], root
    else:
        # The specs of musl's driver name files after the last option.
        full, where = [command[0], *command[1:-1], f"-Clink-arg={prefix}" if command[0] == "rustc" else prefix, "-o", folder/"out", command[-1]], root
    p = subprocess.run(full, cwd=where, capture_output=True, text=True, env=env)
    rows = log.read_text().splitlines() if log.exists() else []
    shutil.rmtree(folder, ignore_errors=True)
    require(rows and (several or len(rows) == 1), (command, p.stderr, rows))
    return [(kind, mode, command, answer + (", refused by the linker" if status != "0" else ""), route, reasons.strip())
            for answer, route, reasons, status in (row.split("\t") for row in rows)]


def make_archives(root):
    for name, flags, sources in (("libfree.a", "rcs", ["more"]), ("libspare.a", "rcs", ["spare"]), ("libthin.a", "rcsT", ["more"])):
        for source in sources:
            subprocess.run(["gcc", "-c", f"{source}.c", "-o", f"{source}-in-{name}.o"], cwd=root, check=True)
        subprocess.run(["ar", flags, name, *(f"{source}-in-{name}.o" for source in sources)], cwd=root, check=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("survey", type=Path, help="the compiled LinkReferenceCoveredMain")
    parser.add_argument("--all", action="store_true", help="print a line for each link")
    parser.add_argument("--larger", action="store_true", help="link bigger programs and more languages instead, which takes a few minutes")
    parser.add_argument("--dynamic", action="store_true", help="link dynamic programs and shared libraries as distributions and build systems do instead")
    parser.add_argument("--minimum", type=float, default=0, metavar="PERCENT", help="fail if the claim covers a smaller part of the links")
    args = parser.parse_args()
    totals, covered, surprises = Counter(), Counter(), []
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        for name, text in {**HOSTED, **FREE, **LARGER, **SHARED, **PROJECTS}.items():
            (root/name).parent.mkdir(parents=True, exist_ok=True)
            (root/name).write_text(text)
        for name, cc, source in (("libapi.so", "gcc", "api.c"), ("libcxx.so", "g++", "api.cc")):
            subprocess.run([cc, "-shared", "-fPIC", "-o", name, source], cwd=root, check=True)
        make_archives(root)
        tools = root/"tools"
        tools.mkdir()
        for name, linker, flavor in (("ld", "ld.bfd", ""), ("ld.bfd", "ld.bfd", ""), ("ld.lld", "ld.lld", "--flavor ld.lld")):
            (tools/name).write_text(f"#!/bin/sh\nanswer=$('{args.survey.resolve()}' {flavor} \"$@\" | tr '\\n' ' ')\n{shutil.which(linker)} \"$@\"\nstatus=$?\n"
                                    "printf '%s\\t%s\\n' \"$answer\" $status >> \"$SURVEY_LOG\"\nexit $status\n")
            (tools/name).chmod(0o755)
        (tools/"cc").write_text(f"#!/bin/sh\nexec gcc -B{tools} \"$@\"\n")
        (tools/"cc").chmod(0o755)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            chosen = [c for c in (larger() if args.larger else dynamic() if args.dynamic else commands()) if shutil.which(c[2][0])]
            for rows in pool.map(survey, [(root, n, c) for n, c in enumerate(chosen)]):
                for kind, mode, command, answer, route, reasons in rows:
                    totals[kind, mode, answer, route, reasons] += 1
                    covered[kind, answer] += 1
                    # A link that no linker makes says nothing.
                    if answer != "covered" and "refused" not in answer and not all(any(k in x for k in KNOWN) for x in ([reasons] if answer == "error" else reasons.split(", "))):
                        surprises.append((" ".join(command), answer, reasons))
                    if args.all:
                        print(f"{' '.join(command)}\n    {answer}: {route} {reasons}", flush=True)
    for (kind, mode, answer, route, reasons), n in totals.items():
        print(f"{n:4}  {kind:12} {mode:12} {answer:8} {route}  [{reasons}]")
    print(dict(covered))
    taken, made = sum(n for (_, answer), n in covered.items() if answer == "covered"), sum(n for (_, answer), n in covered.items() if "refused" not in answer)
    print(f"The claim covers {taken} of {made} links that the linker makes")
    require(not surprises, f"links outside of the claim for a reason that KNOWN does not have: {surprises}")
    require(args.minimum*made <= 100*taken, f"the claim covers less than {args.minimum}% of the links")


if __name__ == "__main__":
    main()
