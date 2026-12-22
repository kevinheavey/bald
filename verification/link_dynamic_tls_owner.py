"""Compare private TLS requests in independently linked constructor bodies."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_dynamic_tls_callbacks import FLAGS, IE, MODES
from link_dynamic_tls_indirect import build
from link_libc import INTERP
from link_libc_throw import execute
from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name


SOURCE = """
static __thread volatile int state = 1;
static __thread volatile int spare = 3;
__attribute__((constructor(101))) static void add(void) {
#ifdef CHECK_START
    if (state == 3) __builtin_trap();
#endif
    state += 6;
}
__attribute__((constructor(102))) static void prod(void) { state *= 6; }
int value(void) { return state; }
int other(void) { return spare; }
"""
CLIENT = "int value(void); int main(void) { return value(); }"
MODES_WITH_STARTUP = [*MODES, "--compare-startup"]
FAIL = "different library callback sequence"


def arrays(data, sec, packed):
    base, n = sec[".init_array"]
    require(n == 16, sec[".init_array"])
    if packed:
        require(".relr.dyn" in sec, "missing packed relative relocations")
        return base, base+8
    a, b = sorted((slot, p+16) for p, slot, k, _, _ in rela_entries(data, sec, ".rela.dyn")
                  if k == 8)
    return a[1], b[1]


def fields():
    data = Path("hooks.o").read_bytes()
    sec = sections(data)
    [table] = [s for s in sec if s.startswith(".rela.text.") and s.endswith(".add")]
    return [(off, k) for _, off, k, _, _ in rela_entries(data, sec, table)]


def mutate(ref, out, args, lib, original, data, model, packed):
    sec = sections(data)
    rows = [r for tab in (".rela.dyn", ".rela.plt") if tab in sec for r in rela_entries(data, sec, tab)]
    a, b = arrays(data, sec, packed)
    addr = struct.unpack_from("<Q", data, a)[0]
    pc = at(data, addr)
    raw = without_sections(data)
    bad = bytearray(raw)
    bad[a:a+8], bad[b:b+8] = bad[b:b+8], bad[a:a+8]
    lib.write_bytes(bad)
    execute(out, [12])
    for mode in MODES_WITH_STARTUP:
        run(ref, mode, out, *args, original, "--against", lib, failure=FAIL)

    # Change only the first constructor. The exported reader and
    # the complete set of private slots and TLS bytes stay identical.
    uses = fields()
    access = [off for off, k in uses if k in (19, 20, 22, 34)]
    expected = 2 + int(packed) if model == "gd" else 1
    require(len(access) == expected, uses)
    bad = bytearray(raw)
    if model == "ld":
        # The pair still addresses the right module. Change the store
        # to point at the other object within the same template.
        off = max(off for off, k in uses if k == 21)
        bad[pc+off] ^= 4
    else:
        kind = {"ie": 18, "desc": 36, "gd": 16}[model]
        slots = [slot for _, slot, k, i, _ in rows if k == kind and i == 0]
        off = access[-1]
        here = addr+off+4
        target = here+struct.unpack_from("<i", data, pc+off)[0]
        require(len(slots) == 2 and target in slots, (slots, target))
        [alt] = [slot for slot in slots if slot != target]
        struct.pack_into("<i", bad, pc+off, alt-here)
    lib.write_bytes(bad)
    execute(out, [6])
    run(ref, "--compare-tls", out, *args, original, "--against", lib, failure=FAIL)

    # Damage an operand in each resolver call, the descriptor call
    # register, or the original MOV register. No input was changed.
    edits = [off for off, k in uses if k in (4, 41, 42, 35)]
    if model == "ie":
        edits.append(access[0]-1)
    require(edits, uses)
    for off in edits:
        bad = bytearray(raw)
        bad[pc+off] ^= 1
        lib.write_bytes(bad)
        run(ref, "--compare-unwind", out, *args, original, "--against", lib, failure=FAIL)
    lib.write_bytes(raw)


def compare(ref, tools, model, flags, packed):
    extra = ["-fcf-protection=full", "-fno-plt"] if packed else ["-fplt"]
    if model == "gd" and packed:
        extra.append("-DCHECK_START")
    build("gcc", "hooks.o", ["-ffunction-sections", *flags, *extra], SOURCE)
    build("gcc", "client.o", ["-fPIE"], CLIENT)
    lib = Path("hooks.so")
    opts = [*(["-z", "pack-relative-relocs"] if packed else []),
            "-shared", "-soname", lib, "hooks.o"]
    args = [*FLAGS, "client.o"]
    out = Path("client")
    original = Path("first.so")
    link(ref, original, opts)
    original.write_bytes(without_sections(original.read_bytes()))
    link(ref, out, [*args, original])
    loader = [INTERP] if model in ("gd", "ld") else []
    for tool in [ref, *tools]:
        if tool == ref:
            lib.write_bytes(original.read_bytes())
        else:
            run(tool, "--eh-frame-hdr", "-o", lib, *opts, *loader)
        data = lib.read_bytes()
        lib.write_bytes(without_sections(data))
        execute(out, [42])
        for mode in MODES_WITH_STARTUP:
            run(ref, mode, out, *args, original, "--against", lib)
        if tool != ref:
            run(ref, "--compare-unwind", out, *args, lib, "--against", original)
            mutate(ref, out, args, lib, original, data, model, packed)


def mixed(ref, tools, tag, flags, direct):
    # Only the callbacks use GD or TLSDESC. Exported reads use IE.
    # A linker can rewrite both callbacks and remove their extra slots.
    decl = '__attribute__((visibility("hidden"))) __thread volatile int '
    hidden = '__attribute__((visibility("hidden")))'
    first = hidden if direct else "__attribute__((constructor)) static"
    final = hidden if direct else "__attribute__((destructor)) static"
    build("gcc", "hooks.o", ["-ffunction-sections", *flags], f"""
{decl}state = 1, last = 3;
{first} void add(void) {{ state += 41; }}
{final} void finish(void) {{ last += 6; }}
""")
    build("gcc", "reader.o", IE, "extern "+decl+"state, last;"+
          "int value(void) {return state;} int other(void) {return last;}")
    build("gcc", "client.o", ["-fPIE"], CLIENT)
    objects = ["hooks.o", "reader.o"]
    inputs = list(objects)
    if direct:
        # Supply the prologue and epilogue to the native linkers.
        # The reference writer emits these around the same call fragments.
        parts = ""
        start = ""
        end = ""
        for name, fn in [("init", "add"), ("fini", "finish")]:
            section = f'.section .{name},"ax",@progbits\n'
            parts += section + f'call {fn}\n'
            start += section + f'.globl _{name}\n.hidden _{name}\n_{name}:\nendbr64\nsub $8,%rsp\n'
            end += section + 'add $8,%rsp\nret\n'
        objects.append(assemble("parts", parts))
        inputs = [assemble("start", start), *objects, assemble("end", end)]
    args = [*FLAGS, "client.o"]
    lib = Path("mixed.so")
    original = Path("first.so")
    opts = ["-shared", "-soname", lib]
    link(ref, original, [*opts, *objects])
    original.write_bytes(without_sections(original.read_bytes()))
    out = Path("client")
    link(ref, out, [*args, original])
    loader = [] if tag == "desc" else [INTERP]
    for tool in tools:
        run(tool, "--eh-frame-hdr", "-o", lib, *opts, *inputs, *loader)
        data = lib.read_bytes()
        sec = sections(data)
        lib.write_bytes(without_sections(data))
        execute(out, [42])
        for mode in MODES_WITH_STARTUP:
            run(ref, mode, out, *args, original, "--against", lib)
            run(ref, mode, out, *args, lib, "--against", original)
        if tool != "ld.bfd":
            continue
        # Check the actual rewrite and corrupt it independently at
        # startup and teardown. Keep every exported reader unchanged.
        rows = [r for tab in (".rela.dyn", ".rela.plt") if tab in sec
                for r in rela_entries(data, sec, tab) if r[2] in (16, 18, 36)]
        require([r[2] for r in rows] == [18, 18], rows)
        syms, length = sec[".symtab"]
        for fn in [b"add", b"finish"]:
            [entry] = [struct.unpack_from("<Q", data, syms+24*i+8)[0] for i in range(length//24)
                       if symbol_name(data, sec, i, False) == fn]
            pc = at(data, entry)
            op = b"\x48\x8b\x05" if tag == "desc" else b"\x64\x48\x8b\x04\x25"
            hit = data.index(op, pc, pc+32)
            off = hit+(7 if tag == "desc" else 9)
            bad = without_sections(data)
            bad[off] ^= 1
            lib.write_bytes(bad)
            for mode in MODES:
                run(ref, mode, out, *args, original, "--against", lib, failure=FAIL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root:
        for tag, flags in [("gd", ["-O0"]), ("got", ["-O0", "-fno-plt"]),
                           ("desc", ["-mtls-dialect=gnu2"])]:
            for direct in [False, True]:
                folder = Path(root)/f"mixed-{tag}-{direct}"
                folder.mkdir()
                with chdir(folder):
                    mixed(ref, tools, tag, flags, direct)
        for model, flags in [("ie", IE), ("gd", ["-O0"]), ("ld", ["-ftls-model=local-dynamic"]),
                             ("desc", ["-mtls-dialect=gnu2"])]:
            for packed in [False, True]:
                folder = Path(root)/f"{model}-{packed}"
                folder.mkdir()
                with chdir(folder):
                    compare(ref, tools, model, flags, packed)
    print("Private TLS callback targets, resolver calls, packed arrays and stripped replacements passed")


if __name__ == "__main__":
    main()
