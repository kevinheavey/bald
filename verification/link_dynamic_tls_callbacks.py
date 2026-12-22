"""Follow symbol-valued TLS callbacks through the application's dependency order."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import rela_entries, require, run, symbol_name


MODES = ["--compare-tls", "--compare-unwind"]
FLAGS = ["-rpath", "$ORIGIN", *ARGS]
IE = ["-ftls-model=initial-exec"]


def library(ref, tool, out, *inputs):
    options = ["-rpath", "$ORIGIN", "-shared", "-soname", out, *inputs]
    if tool == ref:
        link(ref, out, options)
    else:
        run(tool, "--eh-frame-hdr", "-o", out, *options)
    run(ref, "--compare-unwind", out, *options)


def override(ref, tools):
    build("gcc", "pub.o", IE, """
__thread int state = 1;
__attribute__((constructor)) void begin(void) { state += 41; }
int value(void) { return state; }
""")
    build("gcc", "caller.o", ["-fPIE"], """
extern int anchor(void), value(void);
static __thread volatile int penalty;
int main(void) { return anchor()+value()+penalty; }
""")
    for name, body in [("over", "void begin(void) {}"), ("missing", ""), ("bad", "int begin = 1;")]:
        build("gcc", "over.o", [], body+" int anchor(void) { return 0; }")
        run("ld.bfd", "-shared", "-soname", "over.so", "--eh-frame-hdr", "-o", name+".so", "over.o")
    opts = [*FLAGS, "caller.o", "--as-needed"]
    for j, tool in enumerate(tools):
        lib = f"pub{j}.so"
        library(ref, tool, lib, "pub.o")
        for i, order in enumerate([["over.so", lib], [lib, "over.so"]]):
            out = Path(f"precedence-{j}-{i}")
            link(ref, out, [*opts, *order])
            require(needed(out)[-2:] == order, needed(out))
            execute(out, [42 if i else 1])
            for mode in MODES:
                run(ref, mode, out, *opts, *order)
                # Dropping the override matters only if it was the winner.
                if i:
                    run(ref, mode, out, *opts, *order, "--against", lib, "missing.so")
                else:
                    run(ref, mode, out, *opts, *order, "--against", "missing.so", lib,
                        failure="different TLS library callback binding")
                    run(ref, mode, out, *opts, *order, "--against", "bad.so", lib,
                        failure="invalid TLS library callbacks")
        run(ref, "-o", "invalid", *opts, "bad.so", lib, failure="invalid TLS library callbacks")
        require(not Path("invalid").exists(), "accepted a data definition as a constructor")


def imported(ref, tools):
    build("gcc", "steps.o", [], """
static int count;
void start(void) { count += 3; }
void scale(void) { count *= 4; }
void stop(void) { if (count != 6) __builtin_trap(); }
void trim(void) { count -= 6; }
int total(void) { return count; }
""")
    Path("steps.map").write_text("START_1 { global: start; scale; stop; trim; total; local: *; };")
    run("ld.bfd", "-shared", "-soname", "steps.so", "--eh-frame-hdr", "--version-script", "steps.map",
        "-o", "steps.so", "steps.o")
    build("gcc", "init.o", IE, """
extern void start(void), scale(void), stop(void), trim(void);
extern int total(void);
__attribute__((used,aligned(8),section(".init_array"))) void (*init[])(void) = {start,scale};
__attribute__((used,aligned(8),section(".fini_array"))) void (*fini[])(void) = {stop,trim};
__thread int state = 30;
int value(void) { return state + total(); }
""")
    build("gcc", "main.o", ["-fPIE"], "extern int value(void); int main(void) { return value(); }")
    for j, tool in enumerate(tools):
        lib = f"steps{j}.so"
        library(ref, tool, lib, "init.o", "steps.so")
        out = Path(f"indirect-{j}")
        opts = [*FLAGS, "main.o", lib, "--runtime", "steps.so"]
        link(ref, out, opts)
        require(lib in needed(out) and "steps.so" not in needed(out), needed(out))
        execute(out, [42])
        data = Path(lib).read_bytes()
        sec = sections(data)
        rows = {symbol_name(data, sec, i, True): p for p, _, k, i, _ in
                rela_entries(data, sec, ".rela.dyn") if k == 1}
        for first, second in [(b"start", b"scale"), (b"stop", b"trim")]:
            a, b = rows[first], rows[second]
            for size in [24, 8]:
                # Moving whole records preserves both destinations.
                # Moving only r_offset swaps the actual callbacks.
                changed = without_sections(data)
                changed[a:a+size], changed[b:b+size] = changed[b:b+size], changed[a:a+size]
                Path("changed.so").write_bytes(changed)
                run(ref, "--compare-unwind", out, *opts, "--against", "changed.so",
                    failure="different TLS library callback binding" if size == 8 else None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        override(ref, tools)
        imported(ref, tools)
    print("TLS callback preemption, versioned imports, finalizer order and independent providers passed")


if __name__ == "__main__":
    main()
