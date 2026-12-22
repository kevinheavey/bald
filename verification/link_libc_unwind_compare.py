"""Compare loaded frame programs and call targets across independent glibc PIEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic_objects import link
from link_libc import ARGS, TRACE, exercise
from link_reference_frame_audit import without_sections
from link_reference_tools import assemble, at, require, run


def word(data, p):
    return struct.unpack_from("<I", data, p)[0]


def signed(data, p):
    return struct.unpack_from("<i", data, p)[0]


def directory(data):
    ph = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    [hdr] = [p for p in range(ph, ph+56*count, 56) if word(data, p) == 0x6474e550]
    off, base = struct.unpack_from("<QQ", data, hdr+8)
    require(word(data, off) == 0x3b031b01 and at(data, base) == off, "unknown unwind header")
    entries = {}
    for i in range(word(data, off+8)):
        p = off+12+8*i
        pc, fde = base+signed(data, p), base+signed(data, p+4)
        q = at(data, fde)
        require(fde+8+signed(data, q+8) == pc, "inconsistent index key")
        entries[pc] = (p, q, at(data, fde+4-word(data, q+4)))
    return hdr, off, entries


def main_pc(data):
    entry = struct.unpack_from("<Q", data, 24)[0]
    start = at(data, entry)
    p = data.index(b"\x48\x8d\x3d", start, start+36)+3
    return entry+(p-start)+4+signed(data, p)


def compare(ref, out, args, stdout=b""):
    for path in (out, Path("no-sections")):
        if path != out:
            path.write_bytes(without_sections(out.read_bytes()))
            path.chmod(0o700)
        run(ref, "--compare-unwind", path, *args)
        exercise(path, stdout)


def mutations(ref, out, args):
    data = out.read_bytes()
    hdr, head, rows = directory(data)
    main = main_pc(data)
    key, fde, cie = rows[main]

    def reject(bad, why="uncaught exception"):
        Path("changed").write_bytes(without_sections(bad))
        run(ref, "--compare-unwind", "changed", *args, failure=why)

    for p in (hdr+4, head, head+4, head+8, key, key+4, cie+18, fde, fde+4, fde+8,
              fde+12, fde+16, at(data, main)):
        bad = bytearray(data)
        bad[p] ^= 1
        reject(bad)

    # glibc may mark RIP undefined in the FDE after ENDBR64.
    entry = struct.unpack_from("<Q", data, 24)[0]
    if entry in rows:
        pos = rows[entry][1]+17
        if data[pos:pos+3] == b"\x44\x07\x10":
            for offset, value in [(0, 0x43), (2, 15)]:
                bad = bytearray(data)
                bad[pos+offset] = value
                reject(bad, "unmatched candidate frame")

    # A perfectly decodable CFA change at the original PC.
    rule = data.index(b"\x0e\x10", fde+17, fde+word(data, fde)+4)
    bad = bytearray(data)
    bad[rule+1] = 24
    reject(bad, "different runtime CFA program")

    # Move the index and FDE together. They still describe the same
    # range as each other, but miss the start of the original function.
    bad = bytearray(data)
    for pos in [key, fde+8]:
        struct.pack_into("<i", bad, pos, signed(data, pos)+1)
    reject(bad)

    # A genuine rel32 field can still be directed to the wrong frame.
    start = at(data, main)
    [field] = [i+1 for i in range(word(data, fde+12)-4) if data[start+i] == 0xe8 and
               main+i+5+signed(data, start+i+1) in rows]
    bad = bytearray(data)
    struct.pack_into("<i", bad, start+field, -field-4)
    reject(bad, "changed runtime control transfer")

    for pc, (_, q, _) in rows.items():
        a = at(data, pc)
        if data[a:a+2] == b"\xff\x35":
            # Keep all user FDEs and change only the extra PLT frame.
            for pos in (a+2, a+16+2, q+18):
                bad = bytearray(data)
                bad[pos] ^= 1
                reject(bad)
    return len(rows), key, fde


def twins(ref, tools):
    # Byte-identical local functions have distinct incoming rel32 calls.
    objects = []
    for name, pad in (("first", ""), ("second", "nop")):
        objects.append(assemble(name, f"""
.section .text.twin,"ax",@progbits
.type twin,@function
twin:
.cfi_startproc
    mov $21,%eax
    ret
.cfi_endproc
.size twin,.-twin
.section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
    sub $8,%rsp
.cfi_adjust_cfa_offset 8
    call twin
    add $8,%rsp
.cfi_adjust_cfa_offset -8
    {pad}
    ret
.cfi_endproc
.size {name},.-{name}
"""))
    run("gcc", "-O2", "-fPIE", "-fasynchronous-unwind-tables", "-c", "-x", "c", "-",
        "-o", "main.o", source="int first(void), second(void); int main(void) {return first()+second();}")
    args = [*ARGS, "main.o", *objects]
    link(ref, "lean", args)
    exercise(Path("lean"), b"")
    for _, driver in tools:
        # Reverse the two objects so input order cannot resolve the tie.
        run("gcc", driver, "-pie", "-o", "twins", "main.o", *reversed(objects))
        other = Path("twins")
        compare(ref, other, args)
        labels = {name: int(pc, 16) for pc, _, name in (
            line.split() for line in run("nm", "--defined-only", other).splitlines())}
        bad = bytearray(other.read_bytes())
        pc, other_pc = labels["first"], labels["second"]
        q = at(bad, pc)+5
        target = other_pc+9+signed(bad, at(bad, other_pc)+5)
        require(pc+9+signed(bad, q) != target, "expected distinct local calls")
        struct.pack_into("<i", bad, q, target-pc-9)
        Path("one-twin").write_bytes(bad)
        run(ref, "--compare-unwind", "one-twin", *args, failure="unmatched candidate frame")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        tools = [("gnu", "-fuse-ld=bfd")]
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            tools.append(("bald", "-B./bin/"))
        twins(ref, tools)
        for i, compiler in enumerate(["gcc", args.clang]):
            files = ["frames.o"]
            run(compiler, "-O2", "-fPIE", "-ffunction-sections", "-fasynchronous-unwind-tables",
                "-fomit-frame-pointer", "-fno-optimize-sibling-calls", "-fno-plt" if i else "-fplt",
                "-c", "-x", "c", "-", "-o", *files,
                source=TRACE+"\nint unused(void) { return 99; }\n")
            gc = ["--gc-sections"]
            options = [*gc, "-z", "now", *ARGS, *files]
            out = Path(f"ref-{i}")
            link(ref, out, options)
            compare(ref, out, options)
            evidence = set()
            if not i:
                evidence.add(mutations(ref, out, options))
            for name, driver in tools:
                other = Path(f"{name}-{i}")
                run("gcc", driver, "-pie", "-Wl,--gc-sections,-z,pack-relative-relocs",
                    "-o", other, *files)
                compare(ref, other, options)
                if not i:
                    evidence.add(mutations(ref, other, options))
            if not i:
                require(len(evidence) >= 2, "missing independent frame placements")
    print("Independent PIE unwind lookup, caller rules, GC, PLT and control transfer checks passed")


if __name__ == "__main__":
    main()
