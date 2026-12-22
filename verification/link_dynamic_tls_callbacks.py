"""Follow symbolic and private TLS library callbacks through the loader's execution order."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_needed import needed
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS, INTERP
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import at, rela_entries, require, run, symbol_name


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


def private(ref, tools):
    # The same PIE runs with either library. No dynamic function
    # reference records the presence or order of these two callbacks.
    src = """
__thread int state = 1;
__thread int shadow = 1;
int value(void) { return state; }
"""
    hooks = """
__attribute__((constructor(137))) static void twice(void) { state *= 2; }
__attribute__((constructor(211))) static void add(void) { state += 40; }
"""
    build("gcc", "plain.o", IE, src)
    build("gcc", "local.o", IE, src+hooks)
    build("gcc", "read.o", ["-fPIE"], """
extern __thread int state;
extern int value(void);
int main(void) { return state == value() ? state : 2; }
""")
    opts = [*FLAGS, "read.o"]
    args = ["-shared", "-soname", "local.so", "local.o"]
    link(ref, "local.so", args)
    link(ref, "read", [*opts, "local.so"])
    execute(Path("read"), [42])
    Path("missing").mkdir()
    run("ld.bfd", "-shared", "-soname", "local.so", "--eh-frame-hdr", "-o",
        "missing/local.so", "plain.o")
    link(ref, "missing/read", [*opts, "missing/local.so"])
    require(Path("read").read_bytes() == Path("missing/read").read_bytes(), "expected identical PIE")
    execute(Path("missing/read"), [1])
    for mode in MODES:
        run(ref, mode, "missing/read", *opts, "local.so", "--against", "missing/local.so",
            failure="different TLS library callback sequence")
    for j, tool in enumerate(tools[1:]):
        folder = Path(f"private-{j}")
        folder.mkdir()
        native = folder/"local.so"
        run(tool, "--eh-frame-hdr", "-o", native, *args)
        data = native.read_bytes()
        sec = sections(data)
        rows = list(rela_entries(data, sec, ".rela.dyn"))
        a, b = [p for p, _, k, _, _ in rows if k == 8]
        run(ref, "--compare-unwind", "read", *opts, "local.so", "--against", native)
        native.write_bytes(without_sections(data))
        link(ref, folder/"read", [*opts, native])
        execute(folder/"read", [42])
        changed = without_sections(data)
        changed[a:a+8], changed[b:b+8] = changed[b:b+8], changed[a:a+8]
        Path("swapped.so").write_bytes(changed)
        # The leading movq still addresses the same GOT word, but a
        # different TLS symbol now owns its TPOFF64 relocation.
        [word] = [p for p, _, k, i, _ in rows if k == 18 and symbol_name(data, sec, i, True) == b"state"]
        [shadow] = [i for i in range(sec[".dynsym"][1] // 24)
                    if symbol_name(data, sec, i, True) == b"shadow"]
        changed = bytearray(data)
        struct.pack_into("<I", changed, word+12, shadow)
        Path("original.so").write_bytes(data)
        Path("redirected.so").write_bytes(changed)
        run(ref, "--compare-unwind", folder/"read", *opts, "original.so", "--against",
            "redirected.so", failure="different TLS library callback sequence")
        Path("redirected.so").write_bytes(without_sections(changed))
        for mode in MODES:
            run(ref, mode, folder/"read", *opts, "local.so", "--against", native)
            for bad in ["swapped.so", "redirected.so"]:
                run(ref, mode, folder/"read", *opts, "local.so", "--against", bad,
                    failure="different TLS library callback sequence")

        # gcc's extra init/fini routines and array entries are
        # recognized independently of section names and symbols.
        driver = "-fuse-ld=bfd"
        if tool != "ld.bfd":
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(tool)
            driver = "-B./bin/"
        run("gcc", driver, "-shared", "-Wl,-soname,local.so,-z,pack-relative-relocs",
            "-o", native, "local.o", "-Wl,--no-as-needed", "-lc")
        data = native.read_bytes()
        sec = sections(data)
        start, size = sec[".init_array"]
        require(".relr.dyn" in sec and size == 24 and sec[".fini_array"][1] == 8,
                "missing packed CRT callbacks")
        native.write_bytes(without_sections(data))
        execute(folder/"read", [42])
        changed = without_sections(data)
        first, second = struct.unpack_from("<QQ", changed, start)
        struct.pack_into("<QQ", changed, start, second, first)
        Path("packed.so").write_bytes(changed)
        for mode in MODES:
            run(ref, mode, folder/"read", *opts, "local.so", "--against", native)
            run(ref, mode, folder/"read", *opts, "local.so", "--against", "packed.so",
                failure="different TLS library callback sequence")


def dynamic(ref, tools):
    # The function has no retained name in the Lean image. Even
    # without section headers its TLS address and resolver may move.
    build("gcc", "observe.o", ["-fPIE"], """
extern __thread int state;
extern int value(void);
int main(void) { return state == value() ? state : 2; }
""")
    for name, extra in [("gd", []), ("got", ["-fno-plt"]), ("desc", ["-mtls-dialect=gnu2"])]:
        build("gcc", "mutate.o", extra, """
__thread int state = 1, shadow = 1;
__attribute__((constructor)) static void add(void) { state += 41; }
int value(void) { return state; }
""")
        lib = Path(name+".so")
        args = ["-shared", "-soname", lib, "mutate.o"]
        link(ref, lib, args)
        opts = [*FLAGS, "observe.o", lib]
        exe = lib.with_suffix(".pie")
        link(ref, exe, opts)
        execute(exe, [42])
        for j, tool in enumerate(tools[1:]):
            folder = Path(f"{name}-{j}")
            folder.mkdir()
            native = folder/lib
            loader = [] if name == "desc" else [INTERP]
            run(tool, "--eh-frame-hdr", "-o", native, *args, *loader)
            data = native.read_bytes()
            sec = sections(data)
            raw = without_sections(data)
            native.write_bytes(raw)
            link(ref, folder/exe, [*opts[:-1], native])
            execute(folder/exe, [42])
            for mode in MODES:
                run(ref, mode, folder/exe, *opts, "--against", native)
            [shadow] = [i for i in range(sec[".dynsym"][1]//24)
                        if symbol_name(data, sec, i, True) == b"shadow"]
            rows = [r for tab in [".rela.dyn", ".rela.plt"] if tab in sec
                    for r in rela_entries(data, sec, tab)]
            [callback] = [at(data, addr) for _, _, k, _, addr in rows if k == 8]
            sites = [p for p, _, k, i, _ in rows if k in (16, 17, 36) and
                     symbol_name(data, sec, i, True) == b"state"]
            require(len(sites) == (1 if name == "desc" else 2), "missing dynamic TLS request")
            changed = bytearray(raw)
            for p in sites:
                struct.pack_into("<I", changed, p+12, shadow)
            Path("rerouted.so").write_bytes(changed)
            run(ref, "--compare-unwind", exe, *opts, "--against", "rerouted.so",
                failure="different TLS library callback sequence")
            # Keep the slot and name intact but redirect the call or
            # change the register used for TLSDESC_CALL.
            changed = bytearray(raw)
            op = {"gd": b"\x66\x66\x48\xe8", "got": b"\x66\x48\xff\x15",
                  "desc": b"\xff\x10"}[name]
            start = data.index(op, callback, callback+24)
            field = start+1 if name == "desc" else start+len(op)
            changed[field] ^= 1
            Path("changed.so").write_bytes(changed)
            run(ref, "--compare-tls", exe, *opts, "--against", "changed.so",
                failure="different TLS library callback sequence")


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
        private(ref, tools)
        dynamic(ref, tools)
    print("TLS callback preemption, versioned imports, finalizer order and independent providers passed")


if __name__ == "__main__":
    main()
