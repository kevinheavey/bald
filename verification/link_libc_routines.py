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
from link_libc_callbacks import MODES
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name


PROGRAM = """
#define HIDDEN __attribute__((visibility("hidden")))
#ifdef SHARED
#ifdef PRIVATE
static __thread volatile int state = 2;
#else
__thread volatile int state = 2;
#endif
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
__attribute__((destructor(130))) static void second(void) { state *= 4; }
__attribute__((destructor(200))) static void first(void) { state += 6; }
HIDDEN void half(void) { state /= 2; }
HIDDEN void plus_seven(void) { state += 7; }
HIDDEN void verify(void) {
    if (state != 103 && state != 71) __builtin_trap();
}
HIDDEN void unused(void) { state += 101; }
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


def corrupt(ref, data, options, shared):
    # Compute addresses from the ABI and the input alignment requests,
    # independently of section names or symbols in the compared file.
    entries = tags(data)
    for tag in (12, 13):
        address, = struct.unpack_from("<Q", data, entries[tag])
        q = address + (4 if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, address)) else 0)
        start = q+4
        system = tag == 12 and data.startswith(b"\x48\x8b\x05", at(data, start))
        if system:
            start += 14
        if tag == 12:
            pcs = [start, start+5, (start+25) & ~15]
        else:
            first = (start+7) & ~7
            second = (first+20) & ~15
            pcs = [first, second, second+5]
        require(all(data[at(data, pc)] == 0xe8 for pc in pcs), ("unexpected calls", pcs))

        def reject(changes, modes=MODES[1:2] if shared else MODES[:1]):
            bad = without_sections(data)
            for off, fmt, value in changes:
                require(struct.unpack_from("<"+fmt, bad, off)[0] != value, ("unchanged", off))
                struct.pack_into("<"+fmt, bad, off, value)
            Path("bad-routine").write_bytes(bad)
            for mode in modes:
                run(ref, mode, "bad-routine", *options, failure="different startup callbacks")

        reject([(entries[tag], "Q", address+1)])
        reject([(at(data, q+3), "B", 16)])
        reject([(at(data, pcs[0]), "B", 0xe9)])
        reject([(at(data, pcs[-1]+9), "B", 0x90)])
        if system:
            reject([(at(data, q+15), "B", 1)])
        for p, end in zip([start, pcs[0]+5, pcs[1]+5], pcs):
            if p < end:
                reject([(at(data, p), "B", 0x91)])
                break
        # Exchange actual destinations, leaving all opcodes, frame sizes
        # and the symbol table intact. In a DSO one call uses the PLT.
        a, b = pcs[:2]
        x, y = [pc+5+struct.unpack_from("<i", data, at(data, pc+1))[0] for pc in (a, b)]
        reject([(at(data, a+1), "i", y-a-5), (at(data, b+1), "i", x-b-5)],
               MODES[1:] if shared else MODES)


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


def replacement(ref, cc, original, lib, data):
    # The same glibc PIE uses only the reader exported from this DSO.
    # Its constructor and finalizer access private TLS through local calls.
    args = ["-rpath", "$ORIGIN", *ARGS, "observer.o"]
    exe = Path("observe-"+Path(cc).name)
    active = Path("calls.so")
    active.write_bytes(lib.read_bytes())
    if original == lib:
        run("gcc", "-fPIE", "-c", "-x", "c", "-o", "observer.o", "-",
            source="int value(void); int main(void) {return value();}")
        link(ref, exe, [*args, active])
    execute(exe, [42])
    if original == lib:
        return
    for mode in MODES:
        run(ref, mode, exe, *args, original, "--against", active)
        run(ref, mode, exe, *args, active, "--against", original)
    if cc != "gcc":
        return

    # GNU ld can place verify.cold far from verify. The branch must
    # keep its condition and reach the actual UD2 at the new address.
    sec = sections(data)
    start, length = sec[".symtab"]
    [entry] = [struct.unpack_from("<Q", data, start+24*i+8)[0] for i in range(length//24)
               if symbol_name(data, sec, i, False) == b"verify"]
    pc = at(data, entry)
    field = data.index(b"\x0f\x85", pc, pc+36)+2
    dest = entry+(field-pc)+4+struct.unpack_from("<i", data, field)[0]
    target = at(data, dest)
    require(data[target:target+2] == b"\x0f\x0b", "expected split guard in finalizer")
    require(data[field+4] == 0xc3, "expected fallthrough to ret")
    for off, val in [(field-1, b"\x84"), (field, bytes(4)), (target, b"\x90\x90")]:
        bad = without_sections(data)
        bad[off:off+len(val)] = val
        active.write_bytes(bad)
        run(ref, "--compare-unwind", exe, *args, original, "--against", active,
            failure="different library callback sequence")


def exercise(ref, drivers, cc, shared, collect, private=False):
    config = ["-fPIC", "-DSHARED", "-ftls-model=initial-exec"] if shared else ["-fPIE"]
    if private:
        config.append("-DPRIVATE")
    run(cc, "-O2", *config, "-ffunction-sections", "-fdata-sections", "-x", "c",
        "-c", "-o", "handlers.o", "-", source=PROGRAM)
    objects = ["first.o", "handlers.o", "second.o"]
    opts = ["--gc-sections", "-z", "pack-relative-relocs"] if collect else []
    kind = ["-shared", "-soname", "calls.so"] if shared else ARGS
    options = [*opts, *kind, *objects]
    if not shared and not collect:
        malformed(ref, objects)
    for i, driver in enumerate(drivers):
        out = Path(f"{Path(cc).name}-{shared}-{collect}-{private}-{i}")
        if driver:
            flags = ["-shared", "-Wl,-soname,calls.so"] if shared else ["-pie"]
            run("gcc", driver, *flags, *["-Wl,"+o for o in opts], "-o", out, *objects)
        else:
            link(ref, out, options)
            inspect(ref, out, options)
        data = out.read_bytes()
        if collect and cc == "gcc":
            corrupt(ref, data, options, shared)
        if collect:
            out.write_bytes(without_sections(data))
        if shared and private:
            if i == 0:
                original = out
            replacement(ref, cc, original, out, data)
        for mode in (MODES[1:] if shared else MODES):
            run(ref, mode, out, *options)
        if shared:
            load(out)
        else:
            execute(out, [42])


def single(ref, drivers):
    # A local assembler function can use PC32 with a section-symbol
    # addend. Keep its call even when the other routine is absent.
    run("gcc", "-fPIE", "-c", "-x", "c", "-o", "plain.o", "-",
        source="__thread volatile int answer = 42; int main(void) {return answer;}")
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
            for mode in MODES:
                run(ref, mode, out, *options)


def language(ref, drivers, cc):
    # A call through a provider PLT precedes a local throwing function
    # in the same routine. Unwind a cleanup before main first reads TLS.
    obj = assemble("entry", """
.section .init,"ax",@progbits
  call imported@PLT
  call local_start
.section .fini,"ax",@progbits
  call check_exit@PLT
""")
    run(cc, "-fPIC", "-O2", "-ftls-model=initial-exec", "-c", "-x", "c", "-o", "provider.o",
        "-", source="""
__thread volatile int state = 1;
void imported(void) { state *= 4; }
void check_exit(void) { if (state != 42) __builtin_trap(); }
""")
    run("ld.bfd", "-shared", "--eh-frame-hdr", "-soname", "state.so", "-o", "state.so", "provider.o")
    cxx = "g++" if cc == "gcc" else cc
    run(cxx, "-O2", "-fPIE", "-ffunction-sections", "-fdata-sections", "-x", "c++",
        "-c", "-o", "throw.o", "-", source="""
extern "C" __thread volatile int state;
struct Guard { ~Guard() { state *= 5; } };
extern "C" __attribute__((visibility("hidden"))) void local_start() {
    try { Guard g; throw 22; } catch (int n) { state += n; }
}
int main() { return state; }
""")
    inputs = [obj, "throw.o", "state.so"]
    options = ["--gc-sections", "-rpath", "$ORIGIN", *ARGS, *inputs]
    for i, driver in enumerate(drivers):
        out = Path(f"throw-{Path(cc).name}-{i}")
        if driver:
            run("g++", driver, "-Wl,--gc-sections,-rpath,$ORIGIN", "-pie", "-o", out, *inputs)
        else:
            link(ref, out, options)
        execute(out, [42])
        for mode in MODES:
            run(ref, mode, out, *options)
        data = out.read_bytes()
        entries = tags(data)
        start, stop = [struct.unpack_from("<Q", data, entries[t])[0] for t in (12, 13)]
        start += (4 if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, start)) else 0) + (18 if driver else 4)
        stop += (4 if data.startswith(b"\xf3\x0f\x1e\xfa", at(data, stop)) else 0) + 4
        require(data[at(data, start)] == data[at(data, stop)] == 0xe8, "missing provider call")
        other = stop+5+struct.unpack_from("<i", data, at(data, stop+1))[0]
        bad = without_sections(data)
        struct.pack_into("<i", bad, at(data, start+1), other-start-5)
        Path("wrong-import").write_bytes(bad)
        run(ref, "--compare-unwind", "wrong-import", *options, failure="different startup callbacks")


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
            language(ref, drivers, cc)
            exercise(ref, drivers, cc, True, True, private=True)
            for shared in (False, True):
                for collect in (False, True):
                    exercise(ref, drivers, cc, shared, collect)
    print("Split startup calls, TLS, aligned fragments, teardown, GC and interposition passed")


if __name__ == "__main__":
    main()
