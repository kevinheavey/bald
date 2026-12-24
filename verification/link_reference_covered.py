"""Say which real links the claim about whole links covers.

Compiler drivers call a stand-in for the linker, which asks `LinkReferenceCoveredMain`
about the command and then runs GNU ld. The table shows the stages that each link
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
    "free.rs": "#![no_std]\n#![no_main]\n#[panic_handler] fn stop(_: &core::panic::PanicInfo) -> ! { loop {} }\n"
               "#[no_mangle] pub extern \"C\" fn _start() -> ! { unsafe { core::arch::asm!(\"syscall\", in(\"rax\") 60, in(\"rdi\") 7) }; loop {} }\n",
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


def survey(job):
    """The answer about one link, which is made in a directory of its own."""
    root, number, (kind, mode, command) = job
    folder = root/f"link{number}"
    folder.mkdir()
    log = folder/"log"
    prefix = f"-B{root/'tools'}"
    full = [*command[:-1], f"-Clink-arg={prefix}" if command[0] == "rustc" else prefix, "-o", folder/"out", command[-1]]
    p = subprocess.run(full, cwd=root, capture_output=True, text=True, env={**os.environ, "SURVEY_LOG": str(log)})
    shutil.rmtree(folder) if (rows := log.read_text().splitlines() if log.exists() else []) else None
    require(len(rows) == 1, (command, p.stderr, rows))
    answer, route, reasons = rows[0].split("\t")
    return kind, mode, command, answer + (", refused by GNU ld" if p.returncode else ""), route, reasons


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("survey", type=Path, help="the compiled LinkReferenceCoveredMain")
    parser.add_argument("--all", action="store_true", help="print a line for each link")
    args = parser.parse_args()
    totals, covered = Counter(), Counter()
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        for name, text in {**HOSTED, **FREE}.items():
            (root/name).write_text(text)
        tools = root/"tools"
        tools.mkdir()
        real = shutil.which("ld.bfd")
        (tools/"ld").write_text(f"#!/bin/sh\n'{args.survey.resolve()}' \"$@\" >> \"$SURVEY_LOG\"\nexec {real} \"$@\"\n")
        (tools/"ld").chmod(0o755)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for kind, mode, command, answer, route, reasons in pool.map(survey, [(root, n, c) for n, c in enumerate(commands())]):
                totals[kind, mode, answer, route, reasons] += 1
                covered[kind, answer] += 1
                if args.all:
                    print(f"{' '.join(command)}\n    {answer}: {route} {reasons}")
    for (kind, mode, answer, route, reasons), n in totals.items():
        print(f"{n:4}  {kind:12} {mode:12} {answer:8} {route}  [{reasons}]")
    print(dict(covered))


if __name__ == "__main__":
    main()
