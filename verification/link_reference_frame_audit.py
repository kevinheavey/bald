"""Check compact FDEs against ET_REL code and rules at independently recovered placements."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_reference_tools import assemble, at, compare_file, execute, require, run, static_link, strict, symbols


START = """
.globl _start
_start:
    mov $37,%edi
    call first
    mov %eax,%edi
    mov $60,%eax
    syscall
"""
EMPTY = """
.globl _start
_start:
    mov $42,%edi
    mov $60,%eax
    syscall
.section .text.dead,"ax",@progbits
dead:
    .cfi_startproc
    ret
    .cfi_endproc
"""
PAIRS = """
.section .text.removed,"ax",@progbits
.globl removed
removed:
    .cfi_startproc
    mov $3,%eax
    ret
    .cfi_endproc

.section .text.pair,"ax",@progbits
.globl first
first:
    .cfi_startproc
    push %rbp
    .cfi_def_cfa_offset 16
    .cfi_offset %rbp,-16
    mov %rsp,%rbp
    .cfi_def_cfa_register %rbp
    call step
    pop %rbp
    .cfi_def_cfa %rsp,8
    ret
    .cfi_endproc
    .space 8,0x90
.globl sibling
sibling:
    .cfi_startproc
    mov $42,%eax
    ret
    .cfi_endproc
"""
WORKER = """
__attribute__((noinline)) int step(int n) {
    volatile int storage[10];
    storage[1] = n;
    return storage[1] + 5;
}
int dropped(void) { return 21; }
"""


def without_sections(data):
    # Neither the section names nor symbol table are available.
    image = bytearray(data)
    image[40:48] = bytes(8)
    image[58:64] = bytes(6)
    return image


def audit(ref, out, args):
    run(ref, "--audit", out, *args)
    Path("stripped").write_bytes(without_sections(Path(out).read_bytes()))
    run(ref, "--audit-stripped", "stripped", *args)


def damaged(ref, out, args):
    data = Path(out).read_bytes()
    names = symbols(Path(out))
    require("removed" not in names and "dropped" not in names, "dead code survived GC")
    ph = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    [hdr] = [p for p in range(ph, ph+56*count, 56) if struct.unpack_from("<I", data, p)[0] == 0x6474e550]
    off, addr = struct.unpack_from("<QQ", data, hdr+8)
    _, back, n = struct.unpack_from("<IiI", data, off)
    require(n == 3 and at(data, addr) == off, "wrong compact count")
    cie = at(data, addr+4+back)
    entries = {}
    for i in range(n):
        entry = off+12+i*8
        key, ptr = struct.unpack_from("<ii", data, entry)
        entries[addr+key] = (entry, at(data, addr+ptr))
    require(set(entries) == {names[s][0] for s in ("first", "sibling", "step")}, "wrong FDE")
    first = names["first"][0]
    key, fde = entries[first]
    rule = data.index(b"\x0e\x10", fde+17, fde+4+struct.unpack_from("<I", data, fde)[0])
    for p in [hdr+4, hdr+8, hdr+32, off+4, off+8, cie+18, key, key+4, fde,
              fde+4, fde+8, fde+12, fde+16, rule+1, at(data, first)]:
        buf = bytearray(data)
        buf[p] ^= 1
        Path("bad").write_bytes(without_sections(buf))
        run(ref, "--audit-stripped", "bad", *args, failure="uncaught exception")
    # Move both a key and its physical range into the padding before
    # the sibling. The index still agrees with the stream.
    buf = bytearray(data)
    for p in [key, fde+8]:
        delta, = struct.unpack_from("<i", data, p)
        struct.pack_into("<i", buf, p, delta+1)
    Path("bad").write_bytes(buf)
    run(ref, "--audit", "bad", *args, failure="wrong live frames")
    # A duplicate key pointing to the corresponding original record
    # also passes a per-row pointer/key check.
    buf = bytearray(data)
    sibling, _ = entries[names["sibling"][0]]
    buf[sibling:sibling+8] = buf[key:key+8]
    Path("bad").write_bytes(buf)
    run(ref, "--audit", "bad", *args, failure="wrong live frames")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    if shutil.which("ld.lld"):
        tools.append("ld.lld")
    with tempfile.TemporaryDirectory() as root, chdir(root):
        start = assemble("begin", START)
        pair = assemble("pair", PAIRS)
        flags = ["--gc-sections", "--eh-frame-hdr"]
        dead = assemble("dead", EMPTY)
        for tool in tools:
            out = f"{Path(tool).name}-empty"
            run(*(static_link(ref) if tool == ref else [tool]), "-o", out, *flags, dead)
            audit(ref, out, [*flags, dead])
            execute(Path(out), 42)
        for i, (cc, opt) in enumerate([("gcc", "-O0"), (args.clang, "-O2")]):
            run(cc, opt, "-fno-pic", "-ffunction-sections", "-fasynchronous-unwind-tables",
                "-x", "c", "-c", "-o", "worker.o", "-", source=WORKER)
            run("ar", "rcs", "worker.a", "worker.o")
            obj = "worker.a" if i == 0 else "worker.o"
            inputs = [start, pair, obj]
            for tool in tools:
                out = f"{Path(tool).name}-{i}"
                if tool == ref:
                    run(*static_link(ref), "-o", out, *flags, *inputs)
                    compare_file(ref, out, "-static", *flags, *inputs)
                    strict(ref, "strict", *flags, *inputs)
                    execute(Path("strict"), 42)
                    audit(ref, "strict", [*flags, *inputs])
                    damaged(ref, "strict", [*flags, *inputs])
                else:
                    order = inputs if i == 0 else list(reversed(inputs))
                    run(tool, "-static", "-o", out, *flags, *order)
                execute(Path(out), 42)
                audit(ref, out, [*flags, *inputs])
                damaged(ref, out, [*flags, *inputs])
    print("Unwind audits passed across live and discarded FDEs, stripped images and changed PC ranges")


if __name__ == "__main__":
    main()
