"""Mixed, unaligned fields and their literal neighbors in a static table."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, named_sections, require, run, symbols


def check_dense(ref, producers):
    row = struct.Struct("<BQIiQB")
    count = 256
    start = assemble("dense-start", f"""
        .globl _start
        _start:
            mov records+{(count-1)*row.size+1}(%rip), %rax
            movzbl (%rax), %edi
            mov $60, %eax
            syscall
        .data
        .globl values
        .type values,@object
        values: .space {count-1}
                .byte 42
        .size values, .-values
    """)
    member = assemble("dense-table", f"""
        .section .rodata.records,"a",@progbits
        .globl records
        records:
        .set n,0
        .rept {count}
            .byte 0xa5
            .quad values+n
            .long values@SIZE
            .long values-.
            .quad values@SIZE+7
            .byte 0x5a
            .set n,n+1
        .endr
    """)
    run("ar", "rcsT", "dense.a", member)
    inputs = ["--gc-sections", start, "dense.a"]
    for tool, path in images(ref, producers, "dense", inputs, 42):
        stripped(ref, path, inputs)
        syms = symbols(path)
        base = syms["records"][0]
        values = syms["values"][0]
        data = path.read_bytes()
        pos = at(data, base)
        for i in range(count):
            place = base + row.size*i + 13
            expected = (0xa5, values+i, count, values-place, count+7, 0x5a)
            require(row.unpack_from(data, pos+row.size*i) == expected, (path, i))
        if tool == ref:
            for offset in (0, 1, 9, 13, 17, row.size-1):
                stale = bytearray(data)
                stale[pos+row.size*(count//2)+offset] ^= 1
                Path("wrong-record").write_bytes(stale)
                for audit in ("--audit", "--audit-stripped"):
                    run(ref, audit, "wrong-record", *inputs, failure="observed bytes")

    # Move the first SIZE field into the last byte of the pointer.
    # Deduplicating the set of covered bytes must preserve both writes.
    bad = bytearray(Path(member).read_bytes())
    rela, = named_sections(bad, ".rela.rodata.records")
    off, = struct.unpack_from("<Q", bad, rela+24)
    require(struct.unpack_from("<Q", bad, off+24)[0] == 9, "unexpected SIZE position")
    struct.pack_into("<Q", bad, off+24, 8)
    Path("overlap-record.o").write_bytes(bad)
    run(ref, "-o", "overlap-record", start, "overlap-record.o", failure="unrepresentable")
    print("Dense static pointer tables, SIZE and PC-relative fields and literal bytes passed")
