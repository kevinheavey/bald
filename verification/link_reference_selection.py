"""Exercise member selection, weak binding and tentative definitions."""

from pathlib import Path
import struct

from link_reference_tools import assemble, at, require, run, symbols


def archive_symbols():
    start = assemble("demand-start", """
        .global _start
        .weak optional
        _start:
            call front
            mov %eax, %edi
            movabs $optional, %rax
            add %eax, %edi
            mov $60, %eax
            syscall
    """)
    first = assemble("demand-first", """
        .global front, original
        front:
            call middle
            add chosen(%rip), %eax
            add original(%rip), %eax
            ret
        .data
        .weak chosen
        chosen:
        original: .long 5
    """)
    middle = assemble("demand-middle", """
        .global middle, chosen
        middle:
            call leaf
            ret
        .data
        chosen: .long 13
    """)
    leaf = assemble("demand-leaf", """
        .weak leaf
        leaf: mov $29, %eax
              ret
    """)
    spare = assemble("demand-spare", """
        .global leaf, optional, unused
        leaf: mov $91, %eax
              ret
        .data
        optional:
        unused: .long 1
    """)
    # Walk backwards twice. The pull for middle upgrades chosen, but
    # finding a weak leaf settles that demand. Optional alone cannot
    # pull the later strong leaf from the same member.
    archive = "demand.a"
    run("ar", "rcs", archive, leaf, spare, middle, first)
    return ("archive-symbols", 29 + 13 + 5, [start, archive], []), [start, leaf, middle, first]


def common_members():
    start = assemble("merge-start", """
        .globl _start
        _start:
            call pull
            add first(%rip), %edi
            add counts(%rip), %edi
            add counts+20(%rip), %edi
            mov $60, %eax
            syscall
        .data
        .globl counts
        counts:
            .long first@SIZE
            .quad first@SIZE-3, first
            .long second@SIZE
            .quad second@SIZE-3, second
    """)
    base = assemble("merge-base", """
        .comm first,31,8
        .comm second,7,128
    """)
    pulled = assemble("merge-pulled", """
        .globl pull
        pull: mov second(%rip), %edi
              ret
        .comm first,16,64
        .comm second,43,2
    """)
    spare = assemble("merge-spare", """
        .comm first,87,256
        .comm second,95,256
    """)
    # Only the call pulls a member. That member tightens the alignment
    # of first and increases the size of second. The spare contributes
    # neither maximum despite appearing earlier in the archive.
    archive = "merge-members.a"
    run("ar", "rcs", archive, spare, pulled)
    return "merged-archive", 31 + 43, [start, base, archive], ["--gc-sections"]


def check_common_members(ref, path, inputs):
    table = symbols(path)
    data = path.read_bytes()
    offset = at(data, table["counts"][0])
    for name, size, alignment, smaller in [("first", 31, 64, 16), ("second", 43, 128, 7)]:
        address, kind = table[name]
        require(kind == "B" and address % alignment == 0, (path, name, kind, address))
        require(struct.unpack_from("<IQQ", data, offset) == (size, size-3, address),
                (path, name, "incorrect COMMON address or size"))
        # Retain the losing size in just one relocation at a time.
        for delta, fmt, value in [(0, "<I", smaller), (4, "<Q", smaller-3)]:
            damaged = bytearray(data)
            struct.pack_into(fmt, damaged, offset + delta, value)
            bad = Path("bad-merge")
            bad.write_bytes(damaged)
            run(ref, "--audit", bad, *inputs, failure="observed bytes")
        offset += 20
    return 4
