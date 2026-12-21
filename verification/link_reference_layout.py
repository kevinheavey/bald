"""Exercise packed x86-64 sections, shared loads and zero-fill tails."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_reference import (
    assemble, at, check_gaps, execute, named_sections, require, run, symbol_table, symbols,
)


def objects():
    main = assemble("entry", """
        .globl _start
        _start:
            call get
            add left(%rip),%eax
            add right(%rip),%eax
            add aux(%rip),%eax
            add tail(%rip),%eax
            add first(%rip),%eax
            add second(%rip),%eax
            add last(%rip),%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
        .data
        .globl left
        left: .long 1
        .section .data.z,"aw"
        .globl tail
        tail: .long 8
        .bss
        .globl first
        first: .skip 5
    """)
    other = assemble("provider", """
        .balign 64
        .globl get
        get: call leaf
             ret
        .section .text.leaf,"ax"
        .balign 16
        .globl leaf
        leaf: mov table(%rip),%eax
              ret
        .section .rodata,"a"
        .globl table
        table: .long 32
        .data
        .balign 64
        .globl right
        right: .long 2
        .section .data.a,"aw"
        .globl aux
        aux: .long 4
        .bss
        .balign 128
        .globl second
        second: .skip 65536
        .section .bss.extra,"aw",@nobits
        .globl last
        last: .skip 4
    """)
    return [main, other]


def section(data, name):
    [row] = named_sections(data, name)
    return row, struct.unpack_from("<I4Q", data, row+4)


def loads(data):
    start = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    for pos in range(start, start+count*56, 56):
        kind, flags, off, addr, _, size, mem, align = struct.unpack_from("<II6Q", data, pos)
        if kind == 1:
            require(align == 4096 and addr % align == off % align, ("load alignment", pos))
            yield flags, pos, addr, size, mem


def check_layout(ref, image, inputs):
    run(ref, "-o", image, *inputs)
    repeat = image.with_suffix(".repeat")
    run(ref, "-o", repeat, *inputs)
    data = image.read_bytes()
    require(data == repeat.read_bytes() and len(data) < 24576, "unstable or sparse output")
    check_gaps(data, image)
    run(ref, "-o", "runtime", "--runtime", *inputs)
    require(Path("runtime").read_bytes() == data, "ordinary layout changed in runtime mode")
    execute(image, 47)
    run(ref, "--check", image, *inputs)
    run(ref, "--audit", image, *inputs)
    run("strip", "-o", "stripped", image)
    run(ref, "--audit-stripped", "stripped", *inputs)
    table = {key: value for key, (value, _) in symbols(image).items()}
    require(table["get"] == table["_start"] + 64, "wrong intra-section code alignment")
    require(table["right"] == table["left"] + 64, "wrong intra-section data alignment")
    require(table["second"] == table["first"] + 128, "wrong intra-section BSS alignment")
    require(table["last"] == table["second"] + 65536, "wrong trailing BSS")
    require(not any(data[at(data, table["left"])+4:at(data, table["right"])]), "nonzero data gap")

    dirs = struct.unpack_from("<Q", data, 40)[0]
    symoff, length, names = symbol_table(data)
    rows = {}
    for pos in range(symoff+24, symoff+length, 24):
        start = names + struct.unpack_from("<I", data, pos)[0]
        rows[data[start:data.index(0, start)].decode()] = pos
    for output, members, kind, flags, align in [
        (".text", ["_start", "get"], 1, 6, 64),
        (".text.leaf", ["leaf"], 1, 6, 16),
        (".data", ["left", "right"], 1, 3, 64),
        (".bss", ["first", "second"], 8, 3, 128),
    ]:
        row, (ty, attrs, addr, off, size) = section(data, output)
        require((ty, attrs, addr) == (kind, flags, table[members[0]]), (output, ty, attrs, addr))
        require(struct.unpack_from("<Q", data, row+48)[0] == align, ("sh_addralign", output))
        for name in members:
            require(struct.unpack_from("<H", data, rows[name]+6)[0] == (row-dirs)//64,
                    ("wrong st_shndx", name))
            require(addr <= table[name] < addr + size, ("outside section", name))
            if kind == 1:
                require(at(data, table[name]) == off + table[name]-addr, ("wrong sh_offset", name))

    ph = list(loads(data))
    require(sorted(p[0] for p in ph) == [4, 4, 5, 6], ("expected four loads", ph))
    [(_, rx, base, size, mem)] = [p for p in ph if p[0] == 5]
    require(base == table["_start"] and size == mem == table["leaf"]+7-base, ("code span", ph))
    [(_, rw, base, size, mem)] = [p for p in ph if p[0] == 6]
    require(base == table["left"] and base+size == max(table["tail"], table["aux"])+4
            and base+mem == table["last"]+4, ("data and BSS span", ph))
    require(table["tail"] < table["aux"], "default input order")

    [bss] = named_sections(data, ".bss")
    for pos, fmt, value in [
        (rx+4, "I", 7), (rw+4, "I", 4), (rw+32, "Q", table["first"]-base+1),
        (rw+40, "Q", mem-1), (rows["right"]+6, "H", 0), (bss+48, "Q", 1),
    ]:
        changed = bytearray(data)
        struct.pack_into("<"+fmt, changed, pos, value)
        Path("broken").write_bytes(changed)
        run(ref, "--check", "broken", *inputs, failure="image does not satisfy")
        if pos in (rx+4, rw+4, rw+32, rw+40):
            run(ref, "--audit-stripped", "broken", *inputs, failure="observed bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        check_layout(ref, Path("packed"), objects())
        print("Packed layout: 1 deterministic link, 10 damaged-image checks")


if __name__ == "__main__":
    main()
