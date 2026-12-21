"""A zero-length file interval cannot alias bytes in the ELF header."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, require, run


def check_bss_load(ref, producers):
    obj = assemble("bss-only", """
        .section .rodata
        .globl value
        value: .long 42
        .comm tentative,4,4
        .text
        .globl _start
        _start: mov value(%rip),%edi; add tentative(%rip),%edi; mov $60,%eax; syscall
    """)
    for tool, path in images(ref, producers, "bss-only", [obj], 42):
        stripped(ref, path, [obj])
        if tool != "ld.bfd":
            continue
        data = path.read_bytes()
        phoff, = struct.unpack_from("<Q", data, 32)
        count, = struct.unpack_from("<H", data, 56)
        rows = [(pos, struct.unpack_from("<IIQQQQQQ", data, pos))
                for pos in range(phoff, phoff + 56 * count, 56)]
        loads = [(pos, row) for pos, row in rows if row[0] == 1]
        [(pos, bss)] = [(pos, row) for pos, row in loads if row[5] == 0 and row[6] > 0]
        # GNU ld can use p_offset=4, overlapping the first load's file
        # interval only if the BSS segment is incorrectly treated as nonempty.
        [head] = [row for _, row in loads if row[2] == 0 and row[5] > 0]
        offset = bss[3] % bss[7]
        require(0 < offset < head[5], (head, bss))
        candidate = Path("bss-overlap")
        clean = bytearray(data)
        struct.pack_into("<Q", clean, pos+8, offset)
        candidate.write_bytes(clean)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, candidate, obj)
        for field, value in [(32, 1), (16, head[3]+offset)]:
            damaged = clean.copy()
            struct.pack_into("<Q", damaged, pos+field, value)
            candidate.write_bytes(damaged)
            for mode in ["--audit", "--audit-stripped"]:
                failure = "PT_LOAD layout" if mode == "--audit" else (
                    "load map" if field == 32 else "cannot locate")
                run(ref, mode, candidate, obj, failure=failure)
    print("BSS-only loads and nonempty file and memory overlap checks passed")
