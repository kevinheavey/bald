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
MODES = {
    "default": [], "-no-pie": ["-no-pie"], "-pie": ["-pie"], "-static": ["-static"], "-static-pie": ["-static-pie"], "-shared": ["-shared", "-fPIC"],
}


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


def survey(job):
    """The answers about the links of one command, which is run in a directory of its own."""
    root, number, (kind, mode, command) = job
    folder = root/f"link{number}"
    folder.mkdir()
    log = folder/"log"
    prefix = f"-B{root/'tools'}"
    env = {**os.environ, "SURVEY_LOG": str(log)}
    if command[0] == "go":
        env.update(CGO_ENABLED="1", GOFLAGS="-mod=mod", GOCACHE=str(folder/"cache"), CC=f"gcc {prefix}")
        full = [*command[:-1], "-o", folder/"out", "."]
    else:
        # The specs of musl's driver name files after the last option.
        full = [command[0], *command[1:-1], f"-Clink-arg={prefix}" if command[0] == "rustc" else prefix, "-o", folder/"out", command[-1]]
    p = subprocess.run(full, cwd=root/"go" if command[0] == "go" else root, capture_output=True, text=True, env=env)
    rows = log.read_text().splitlines() if log.exists() else []
    shutil.rmtree(folder, ignore_errors=True)
    require(rows and (command[0] == "go" or len(rows) == 1), (command, p.stderr, rows))
    return [(kind, mode, command, answer + (", refused by GNU ld" if status != "0" else ""), route, reasons)
            for answer, route, reasons, status in (row.split("\t") for row in rows)]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("survey", type=Path, help="the compiled LinkReferenceCoveredMain")
    parser.add_argument("--all", action="store_true", help="print a line for each link")
    parser.add_argument("--larger", action="store_true", help="link bigger programs and more languages instead, which takes a few minutes")
    args = parser.parse_args()
    totals, covered = Counter(), Counter()
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        (root/"go").mkdir()
        for name, text in {**HOSTED, **FREE, **LARGER}.items():
            (root/name).write_text(text)
        for name, flags, sources in (("libfree.a", "rcs", ["more"]), ("libspare.a", "rcs", ["spare"]), ("libthin.a", "rcsT", ["more"])):
            for source in sources:
                subprocess.run(["gcc", "-c", f"{source}.c", "-o", f"{source}-in-{name}.o"], cwd=root, check=True)
            subprocess.run(["ar", flags, name, *(f"{source}-in-{name}.o" for source in sources)], cwd=root, check=True)
        tools = root/"tools"
        tools.mkdir()
        real = shutil.which("ld.bfd")
        (tools/"ld").write_text(f"#!/bin/sh\nanswer=$('{args.survey.resolve()}' \"$@\")\n{real} \"$@\"\nstatus=$?\n"
                                "printf '%s\\t%s\\n' \"$answer\" $status >> \"$SURVEY_LOG\"\nexit $status\n")
        (tools/"ld").chmod(0o755)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            chosen = [c for c in (larger() if args.larger else commands()) if shutil.which(c[2][0])]
            for rows in pool.map(survey, [(root, n, c) for n, c in enumerate(chosen)]):
                for kind, mode, command, answer, route, reasons in rows:
                    totals[kind, mode, answer, route, reasons] += 1
                    covered[kind, answer] += 1
                    if args.all:
                        print(f"{' '.join(command)}\n    {answer}: {route} {reasons}", flush=True)
    for (kind, mode, answer, route, reasons), n in totals.items():
        print(f"{n:4}  {kind:12} {mode:12} {answer:8} {route}  [{reasons}]")
    print(dict(covered))


if __name__ == "__main__":
    main()
