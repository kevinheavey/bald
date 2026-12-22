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
            add reserved(%rip), %edi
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
            .quad reserved
        .bss
        .balign 32
        .globl reserved
        reserved: .zero 17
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

    def stale(pos, fmt, value):
        damaged = bytearray(data)
        struct.pack_into(fmt, damaged, pos, value)
        bad = Path("bad-merge")
        bad.write_bytes(damaged)
        run(ref, "--audit", bad, *inputs, failure="observed bytes")

    for name, size, alignment, smaller in [("first", 31, 64, 16), ("second", 43, 128, 7)]:
        address, kind = table[name]
        require(kind == "B" and address % alignment == 0, (path, name, kind, address))
        require(struct.unpack_from("<IQQ", data, offset) == (size, size-3, address),
                (path, name, "incorrect COMMON address or size"))
        # Retain the losing size in just one relocation at a time.
        stale(offset, "<I", smaller)
        stale(offset + 4, "<Q", smaller-3)
        offset += 20
    # The regular BSS input can precede or follow the COMMON block.
    # Check both its pointer and the disjoint ranges in either layout.
    base, kind = table["reserved"]
    require(kind == "B" and base % 32 == 0 and struct.unpack_from("<Q", data, offset)[0] == base,
            (path, "incorrect ordinary BSS placement"))
    spans = sorted([(base, 17), (table["first"][0], 31), (table["second"][0], 43)])
    require(all(a + n <= b for (a, n), (b, _) in zip(spans, spans[1:])), (path, "overlapping BSS", spans))
    stale(offset, "<Q", table["first"][0])
    return 5


def interleaved_symbols():
    start = assemble("interleaved-use", """
        .globl _start
        _start:
            mov pending(%rip), %edi
            add replaced(%rip), %edi
            add fixed(%rip), %edi
            add sizes(%rip), %edi
            add sizes+4(%rip), %edi
            add sizes+12(%rip), %edi
            mov $60, %eax
            syscall
        .data
        .globl sizes
        sizes:
            .long pending@SIZE
            .quad replaced@SIZE
            .long fixed@SIZE
            .quad pending, replaced, fixed
    """)
    early = assemble("interleaved-early", """
        .data
        .globl fixed
        .balign 64
        fixed: .long 7
               .zero 24
        .size fixed, .-fixed
        .weak pending, replaced
        pending: .long 101
        replaced: .long 102
        .size pending, 4
        .size replaced, 4
    """)
    first = assemble("interleaved-first", """
        .comm pending,19,4
        .comm replaced,17,8
        .comm fixed,13,8
    """)
    late = assemble("interleaved-late", """
        .data
        .globl replaced
        .balign 64
        replaced: .long 11
                  .zero 20
        .size replaced, .-replaced
        .weak pending
        pending: .long 103
        .size pending, 4
    """)
    last = assemble("interleaved-last", """
        .comm pending,9,64
        .comm replaced,15,16
        .comm fixed,21,16
    """)
    # Only pending remains tentative. The others have real definitions
    # on opposite sides of the first COMMON request.
    return "interleaved", 7 + 11 + 19 + 24 + 28, [start, early, first, late, last], ["--gc-sections"]


def check_interleaved(ref, path, inputs):
    table = symbols(path)
    data = path.read_bytes()
    offset = at(data, table["sizes"][0])
    pending, replaced, fixed = (table[name][0] for name in ("pending", "replaced", "fixed"))
    require(table["pending"][1] == "B" and pending % 64 == 0 and
            table["replaced"][1] == table["fixed"][1] == "D", (path, "incorrect binding"))
    require(struct.unpack_from("<IQIQQQ", data, offset) == (19, 24, 28, pending, replaced, fixed),
            (path, "incorrect selection or symbol size"))
    # Substitute a weak size, a displaced COMMON size and a skipped
    # COMMON size. Also try redirecting a pointer to a valid wrong winner.
    for pos, fmt, value in [(0, "<I", 4), (4, "<Q", 17), (12, "<I", 21), (24, "<Q", fixed)]:
        damaged = bytearray(data)
        struct.pack_into(fmt, damaged, offset + pos, value)
        bad = Path("bad-interleaved")
        bad.write_bytes(damaged)
        run(ref, "--audit", bad, *inputs, failure="observed bytes")
    return 4


def grouped_member():
    start = assemble("group-start", """
        .globl _start
        _start:
            call dispatch
            mov %eax, %edi
            mov $60, %eax
            syscall
    """)

    def group(name, value, size):
        return f"""
            .section .rodata.{name},"aG",@progbits,{name},comdat
            .globl {name}
            {name}: .long {value}
                    .zero {size - 4}
            .size {name}, .-{name}
            .section .data.{name},"awG",@progbits,{name},comdat
            .globl {name}_ptr
            {name}_ptr: .quad {name}
        """

    first = assemble("group-first", group("alpha", 5, 8) + group("beta", 7, 12))
    # The independent call pulls this member. Both duplicate groups
    # lose, including their pointers. The third group must survive.
    member = assemble("group-member", group("alpha", 101, 24) + group("beta", 102, 28) +
                      group("gamma", 11, 16) + """
        .text
        .globl dispatch
        dispatch:
            mov alpha_ptr(%rip), %rdx
            mov (%rdx), %eax
            mov beta_ptr(%rip), %rdx
            add (%rdx), %eax
            mov gamma_ptr(%rip), %rdx
            add (%rdx), %eax
            add group_sizes(%rip), %eax
            add group_sizes+4(%rip), %eax
            add group_sizes+12(%rip), %eax
            ret
        .data
        .globl group_sizes
        group_sizes:
            .long alpha@SIZE
            .quad beta@SIZE
            .long gamma@SIZE
    """)
    archive = "groups.a"
    run("ar", "rcs", archive, member)
    return "group-member", 5 + 7 + 11 + 8 + 12 + 16, [start, first, archive], ["--gc-sections"]


def check_grouped_member(ref, path, inputs):
    table = symbols(path)
    data = path.read_bytes()
    sizes = at(data, table["group_sizes"][0])
    require(struct.unpack_from("<IQI", data, sizes) == (8, 12, 16), (path, "wrong COMDAT sizes"))
    changes = [(sizes, "<I", 24), (sizes + 4, "<Q", 28)]
    for name, value in [("alpha", 5), ("beta", 7), ("gamma", 11)]:
        address = table[name][0]
        pointer = at(data, table[name + "_ptr"][0])
        require(struct.unpack_from("<Q", data, pointer)[0] == address and
                struct.unpack_from("<I", data, at(data, address))[0] == value,
                (path, name, "wrong COMDAT member"))
        changes.append((pointer, "<Q", address + 4))
    for pos, fmt, value in changes:
        damaged = bytearray(data)
        struct.pack_into(fmt, damaged, pos, value)
        bad = Path("bad-group-member")
        bad.write_bytes(damaged)
        run(ref, "--audit", bad, *inputs, failure="observed bytes")
    return len(changes)
