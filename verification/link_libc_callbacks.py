"""Compare callback order, installed words and GNU startup additions in glibc PIEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_indirect import build
from link_libc import ARGS
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import at, rela_entries, require, run, symbol_name


# Preinit runs before numbered constructors. The last destructor
# checks the effects of the other two in reverse priority order.
PROGRAM = """
__thread volatile int state = 1;
static void prepare(void) { state += 2; }
__attribute__((used,section(".preinit_array"))) static void (*early)(void) = prepare;
__attribute__((constructor(132))) static void begin(void) { state *= 4; }
__attribute__((constructor(285))) static void next(void) { state += 8; }
__attribute__((constructor)) static void ready(void) { state *= 2; }
__attribute__((destructor(132))) static void last(void) { if (state != 37) __builtin_trap(); }
__attribute__((destructor(285))) static void remove_one(void) { state -= 6; }
__attribute__((destructor)) static void finish(void) { state += 3; }
int main(void) { return state+2; }
"""
MODES = ["--compare-startup", "--compare-tls", "--compare-unwind"]


def corrupt(ref, data, options, packed):
    sec = sections(data)
    pos, size = sec[".dynamic"]
    tags = {struct.unpack_from("<Q", data, i)[0]: i for i in range(pos, pos+size, 16)}
    rows = {target: p+16 for p, target, k, _, _ in rela_entries(data, sec, ".rela.dyn") if k == 8}

    def value(tag):
        return struct.unpack_from("<Q", data, tags[tag]+8)[0]

    def slot(tag, i):
        target = value(tag)+8*i
        if packed:
            require(target not in rows, "expected a packed callback")
            return at(data, target)
        return rows[target]

    def word(pos):
        return struct.unpack_from("<Q", data, pos)[0]

    def reject(changes, modes=MODES[:1]):
        bad = without_sections(data)
        for p, fmt, v in changes:
            require(struct.unpack_from("<"+fmt, bad, p)[0] != v, ("unchanged", p, v))
            struct.pack_into("<"+fmt, bad, p, v)
        Path("changed").write_bytes(bad)
        for mode in modes:
            run(ref, mode, "changed", *options, failure="different startup callbacks")

    require([value(k) for k in [33, 27, 28]] == [8, 32, 32], "missing callback")
    # The third entry in each array belongs to the startup objects.
    # Drop an application initializer by repeating frame_dummy instead.
    reject([(slot(25, 0), "Q", word(slot(25, 2)))], MODES)
    reject([(slot(32, 0), "Q", word(slot(26, 0)))])
    for tag in [25, 26]:
        a, b = slot(tag, 0), slot(tag, 1)
        reject([(a, "Q", word(b)), (b, "Q", word(a))])
        reject([(slot(tag, 2), "Q", word(a))])
        reject([(tags[tag]+8, "Q", value(tag)+1)])
        reject([(at(data, word(slot(tag, 2))), "B", 0)])
    # Keep the guard load and store consistent, but put their byte
    # inside an initializer relocation. It must be stable at startup.
    routine = word(slot(26, 2))
    q = routine + (4 if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, routine)) else 0)
    guard = value(25)+7
    require(data[at(data, guard)] == 0, "expected an initially clear high byte")
    reject([(at(data, q+2), "i", guard-(q+7)), (at(data, q+42), "i", guard-(q+47))])
    for tag in [12, 13]:
        reject([(tags[tag]+8, "Q", word(slot(25, 0)))])
        reject([(at(data, value(tag)), "B", 0)])
    reject([(tags[32]+8, "Q", value(25))])
    for tag in [33, 27, 28]:
        reject([(tags[tag]+8, "Q", value(tag)-8)])


def shared(ref, bald):
    # Distinguish a locally bound constructor from an interposable
    # definition and a callback imported from the TLS provider.
    build("gcc", "extra.o", ["-ftls-model=initial-exec"],
          "__thread int extra = 1; void start(void) { extra += 41; }")
    run("ld.bfd", "-shared", "-soname", "extra.so", "--eh-frame-hdr", "-o", "extra.so", "extra.o")
    build("gcc", "override.o", [], "void start(void) {} void begin(void) {}")
    run("ld.bfd", "-shared", "-o", "override.so", "override.o")
    own = """
__thread int state = 1;
__attribute__((constructor)) void begin(void) { state += 41; }
int value(void) { return state; }
"""
    external = """
extern void start(void);
void (*p)(void) __attribute__((section(".init_array"),used)) = start;
extern __thread int extra;
int value(void) { return extra; }
"""
    code = "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).value())"
    for kind, src in [("private", own.replace("void begin", "static void begin")),
                      ("public", own), ("import", external)]:
        build("gcc", "callback.o", ["-ftls-model=initial-exec"], src)
        libs = ["extra.so"] if kind == "import" else []
        args = ["-rpath", "$ORIGIN", "-shared", "-soname", "callback.so", "callback.o", *libs]
        for i, tool in enumerate([ref, "ld.bfd"] + ([bald] if bald else [])):
            out = Path(f"{kind}-{i}.so").resolve()
            frames = [] if tool == ref else ["--eh-frame-hdr"]
            run(tool, "-o", out, *frames, *args)
            data = out.read_bytes()
            sec = sections(data)
            ids, n = sec[".dynsym"]
            [other] = [j for j in range(1, n//24) if symbol_name(data, sec, j, True) == b"value"]
            [p] = [p for p, _, k, _, _ in rela_entries(data, sec, ".rela.dyn")
                   if k == (8 if kind == "private" else 1)]
            bad = without_sections(data)
            if kind == "private":
                value, = struct.unpack_from("<Q", data, ids+24*other+8)
                struct.pack_into("<Q", bad, p+16, value)
            else:
                struct.pack_into("<I", bad, p+12, other)
            Path("changed.so").write_bytes(bad)
            out.write_bytes(without_sections(data))
            for mode in MODES[1:]:
                run(ref, mode, out, *args)
                run(ref, mode, "changed.so", *args, failure="different startup callbacks")
            for preload in [False, True]:
                env = ["env", "-u", "LD_LIBRARY_PATH", "-u", "LD_PRELOAD"]
                if preload:
                    env.append("LD_PRELOAD="+str(Path("override.so").resolve()))
                result = run(*env, sys.executable, "-c", code, out)
                expected = 1 if preload and kind != "private" else 42
                require(int(result) == expected, (out, preload, result))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        drivers = [None, "-fuse-ld=bfd"]
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            drivers.append("-B./bin/")
        shared(ref, bald)
        for cc in ["gcc", args.clang]:
            run(cc, "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections", "-x", "c",
                "-c", "-", "-o", "callback.o", source=PROGRAM)
            for i, driver in enumerate(drivers):
                for packed in [False, True]:
                    out = Path(f"{Path(cc).name}-{i}-{int(packed)}")
                    flags = ["-z", "pack-relative-relocs"] if packed else []
                    options = ["--gc-sections", *flags, *ARGS, "callback.o"]
                    if driver:
                        run("gcc", driver, "-pie", "-Wl,--gc-sections", *flags, "-o", out, "callback.o")
                    else:
                        link(ref, out, options)
                    execute(out, [42])
                    data = out.read_bytes()
                    if driver and cc == "gcc":
                        corrupt(ref, data, options, packed)
                    out.write_bytes(without_sections(data))
                    execute(out, [42])
                    for mode in MODES:
                        run(ref, mode, out, *options)
    print("Preinit, ordered constructors, reverse finalizers, packed callbacks and CRT checks passed")


if __name__ == "__main__":
    main()
