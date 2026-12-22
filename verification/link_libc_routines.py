"""Link split .init and .fini calls alongside TLS and glibc callback arrays."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_libc_throw import execute
from link_reference_tools import assemble, at, rela_entries, require, run


PROGRAM = """
#define HIDDEN __attribute__((visibility("hidden")))
#ifdef SHARED
__thread volatile int state = 2;
int value(void) { return state; }
#else
static __thread volatile int state = 1;
static void prepare(void) { state += 1; }
__attribute__((used,section(".preinit_array"))) static void (*early)(void) = prepare;
int main(void) { return state; }
#endif
HIDDEN void times_three(void) { state *= 3; }
void plus_four(void) { state += 4; }
HIDDEN void twice(void) { state *= 2; }
__attribute__((constructor(130))) static void after(void) { state = state * 2 + 2; }
__attribute__((destructor(130))) static void second(void) { state *= 2; }
__attribute__((destructor(200))) static void first(void) { state += 4; }
HIDDEN void half(void) { state /= 2; }
HIDDEN void plus_seven(void) { state += 7; }
HIDDEN void verify(void) {
    if (state != 53 && state != 37) __builtin_trap();
}
HIDDEN void unused(void) { __builtin_trap(); }
"""

FIRST = """
.section .init,"ax",@progbits
  call times_three
  call plus_four@PLT
.section .fini,"ax",@progbits
  .p2align 3
  call half
"""
SECOND = """
.section .init,"ax",@progbits
  .p2align 4
  call twice
.section .fini,"ax",@progbits
  .p2align 4
  call plus_seven
  call verify
"""


def tags(data):
    p, n = sections(data)[".dynamic"]
    return {struct.unpack_from("<Q", data, i)[0]: i+8 for i in range(p, p+n, 16)}


def inspect(ref, out, options):
    data = out.read_bytes()
    entries = tags(data)
    for t in (12, 13):
        address, = struct.unpack_from("<Q", data, entries[t])
        pos = at(data, address)
        require(data.startswith(b"\xf3\x0f\x1e\xfa\x48\x83\xec\x08", pos), "missing landing")
        q = pos+8
        for _ in range(3):
            while data[q] == 0x90:
                q += 1
            require(data[q] == 0xe8, "missing startup call")
            q += 5
        require(data.startswith(b"\x48\x83\xc4\x08\xc3", q), "missing return")
        for i in (entries[t], pos, pos+6, q-2, q+4):
            bad = bytearray(data)
            bad[i] ^= 1
            Path("changed").write_bytes(bad)
            run(ref, "--check", "changed", *options, failure="uncaught exception")


def malformed(ref, objects):
    data = Path("first.o").read_bytes()
    sec = sections(data)
    p, _ = sec[".init"]
    (a, *_), (b, *_) = rela_entries(data, sec, ".rela.init")
    for off, fmt, val in [(p, "B", 0xe9), (p+1, "B", 1), (a+8, "I", 1),
                          (a+16, "q", -3), (b, "Q", 1)]:
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, off, val)
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "invalid", *ARGS, "bad.o", *objects[1:], failure="invalid startup call fragment")
        require(not Path("invalid").exists(), "published a malformed startup routine")


def load(path):
    script = "import ctypes, sys; print(ctypes.CDLL(sys.argv[1]).value())"
    for flags in [[], ["LD_BIND_NOW=1"], ["LD_BIND_NOT=1"]]:
        for override in (False, True):
            preload = ["LD_PRELOAD="+str(Path("override.so").resolve())] if override else []
            value = run("env", "-i", *preload, *flags, sys.executable, "-c", script, path.resolve())
            require(int(value) == (26 if override else 42), (path, override, value))


def exercise(ref, drivers, cc, shared, collect):
    config = ["-fPIC", "-DSHARED", "-ftls-model=initial-exec"] if shared else ["-fPIE"]
    run(cc, "-O2", *config, "-ffunction-sections", "-fdata-sections", "-x", "c",
        "-c", "-o", "handlers.o", "-", source=PROGRAM)
    objects = ["first.o", "handlers.o", "second.o"]
    opts = ["--gc-sections", "-z", "pack-relative-relocs"] if collect else []
    kind = ["-shared", "-soname", "calls.so"] if shared else ARGS
    options = [*opts, *kind, *objects]
    if not shared and not collect:
        malformed(ref, objects)
    for i, driver in enumerate(drivers):
        out = Path(f"{Path(cc).name}-{shared}-{collect}-{i}")
        if driver:
            flags = ["-shared", "-Wl,-soname,calls.so"] if shared else ["-pie"]
            run("gcc", driver, *flags, *["-Wl,"+o for o in opts], "-o", out, *objects)
        else:
            link(ref, out, options)
            inspect(ref, out, options)
        if shared:
            load(out)
        else:
            execute(out, [42])


def single(ref, drivers):
    # A local assembler function can use PC32 with a section-symbol
    # addend. Keep its call even when the other routine is absent.
    run("gcc", "-fPIE", "-c", "-x", "c", "-o", "plain.o", "-", source="int main(void) {return 42;}")
    for kind, tag, missing in [("init", 12, 13), ("fini", 13, 12)]:
        obj = assemble(kind, f"""
.section .text.handler,"ax",@progbits
  nop
.type local_handler,@function
local_handler:
  .cfi_startproc
  ret
  .cfi_endproc
.size local_handler,.-local_handler
.section .{kind},"ax",@progbits
  call local_handler
""")
        data = Path(obj).read_bytes()
        [(_, _, k, _, a)] = rela_entries(data, sections(data), ".rela."+kind)
        require(k == 2 and a % (1 << 64) == (1 << 64)-3, "expected a section symbol")
        options = ["--gc-sections", *ARGS, "plain.o", obj]
        for i, driver in enumerate(drivers):
            out = Path(f"{kind}-{i}")
            if driver:
                run("gcc", driver, "-pie", "-Wl,--gc-sections", "-o", out, "plain.o", obj)
            else:
                link(ref, out, options)
                entries = tags(out.read_bytes())
                require(tag in entries and missing not in entries, entries)
            execute(out, [42])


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
        single(ref, drivers)
        assemble("first", FIRST)
        assemble("second", SECOND)
        run("gcc", "-fPIC", "-c", "-x", "c", "-o", "override.o", "-", source="void plus_four(void) {}")
        run("ld.bfd", "-shared", "-o", "override.so", "override.o")
        for cc in ["gcc", args.clang]:
            for shared in (False, True):
                for collect in (False, True):
                    exercise(ref, drivers, cc, shared, collect)
    print("Split startup calls, TLS, aligned fragments, teardown, GC and interposition passed")


if __name__ == "__main__":
    main()
