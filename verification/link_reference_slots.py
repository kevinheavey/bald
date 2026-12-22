"""Exercise the eager file-symbol arrays on a fresh static link."""

from pathlib import Path
import struct

from link_reference_tools import assemble, at, require, run, symbol_table_header, symbols


def eager_symbols():
    # The file's local prefix includes FILE and SECTION rows. The global
    # references are in a different order from the definitions. Interleave
    # a weak miss and a defined zero, and read both the value and the size.
    # The last entries straddle the x86-64 wide-address threshold.
    caller = Path(assemble("slot-caller", """
        .file "slot-caller.s"
        .global _start
        .weak slot_missing
        _start:
            lea slot_values(%rip), %rcx
            mov 0(%rcx), %rax
            movzbl (%rax), %edi
            mov 8(%rcx), %rax
            add (%rax), %edi
            add %edi, %edi
            add 16(%rcx), %edi
            mov 24(%rcx), %rax
            add (%rax), %edi
            add 32(%rcx), %edi
            add 40(%rcx), %edi
            mov 48(%rcx), %rax
            add (%rax), %edi
            mov 56(%rcx), %rax
            sub 64(%rcx), %rax
            add %eax, %edi
            add 72(%rcx), %edi
            add 80(%rcx), %edi
            mov $60, %eax
            syscall
        .section .rodata
        .local slot_values
        slot_values:
            .quad local_byte, slot_last, slot_missing, slot_head, slot_zero
            .reloc ., R_X86_64_SIZE64, slot_zero
            .quad 0, slot_copy, slot_high, slot_low
            .reloc ., R_X86_64_SIZE64, slot_copy
            .quad 0
            .reloc ., R_X86_64_SIZE32, slot_head
            .long 0
        local_byte: .byte 3
    """))
    # Keep two distinct ELF indices that route to the same global ID.
    data = caller.read_bytes()
    require(data.count(b"slot_copy\0") == data.count(b"slot_head\0") == 1,
            "expected two distinct undefined symbol rows")
    caller.write_bytes(data.replace(b"slot_copy\0", b"slot_head\0"))
    provider = assemble("slot-provider", """
        .data
        .global slot_head, slot_zero, slot_last
        slot_head: .long 11
        .size slot_head, .-slot_head
        .set slot_zero, 0
        .size slot_zero, 7
        slot_last: .long 19
        .global slot_high, slot_low
        .set slot_high, 0x7f000000
        .set slot_low, 0x7effffff
    """)
    return "eager-symbols", 2 * (3 + 19) + 11 + 7 + 11 + 1 + 4 + 4, [caller, provider], []


def check_eager_symbols(ref, path, inputs):
    table = symbols(path)
    head, last = table["slot_head"][0], table["slot_last"][0]
    data = Path(path).read_bytes()
    # Two different ELF symbols resolve to the same definition. Check
    # both address fields and the two size widths, including the high bytes.
    group = struct.pack("<QQQQQQQI", head, 0, 7, head, 0x7F000000, 0x7EFFFFFF, 4, 4)
    require(data.count(group) == 1, (path, "missing repeated addresses or sizes", head))
    start = data.index(group)
    for offset, fmt, value in ((24, "<Q", last), (48, "<Q", 2**32 + 4), (56, "<I", 0)):
        damaged = bytearray(data)
        struct.pack_into(fmt, damaged, start + offset, value)
        broken = Path("bad-repeated")
        broken.write_bytes(damaged)
        run(ref, "--audit", broken, *inputs, failure="observed bytes")
    return 3


def packed_symbols():
    # Each of the three objects contributes to .data. Read a local via
    # STT_SECTION, two globals from a later object and both ends of .bss.
    start = assemble("pack-start", """
        .global _start
        _start:
            movzbl pack_head(%rip), %edi
            add pack_first_zero(%rip), %edi
            lea pack_middle(%rip), %rcx
            mov 0(%rcx), %rax
            add (%rax), %edi
            mov 8(%rcx), %rax
            add (%rax), %edi
            mov 16(%rcx), %rax
            add (%rax), %edi
            mov $60, %eax
            syscall
        .data
        .global pack_head
        pack_head: .byte 3, 5, 7
        .bss
        .global pack_first_zero
        pack_first_zero: .zero 5
    """)
    pointers = assemble("pack-pointers", """
        .data
        .p2align 6
        .byte 0x31, 0x32
        .global pack_middle
        pack_middle: .quad .Lword, pack_tail, pack_hole
        .Lword: .long 11
    """)
    tail = assemble("pack-tail", """
        .data
        .p2align 4
        .byte 0x70
        .global pack_tail
        pack_tail: .long 17
        .bss
        .p2align 5
        .global pack_hole
        pack_hole: .zero 8
    """)
    return "packed-symbols", 3 + 11 + 17, [start, pointers, tail], []


def check_packed_symbols(ref, path, inputs):
    table = symbols(path)
    head, middle, tail, first, hole = (
        table[name][0] for name in ("pack_head", "pack_middle", "pack_tail", "pack_first_zero", "pack_hole")
    )
    data = Path(path).read_bytes()
    require(head % 64 == first % 32 == 0 and (middle - head, tail - head, hole - first) == (66, 97, 32),
            (path, "misaligned packed symbols", head, middle, tail, first, hole))
    require(struct.unpack_from("<QQQ", data, at(data, middle)) == (middle + 24, tail, hole),
            (path, "wrong local, global or BSS address"))
    # Omit only the input contribution offset. All three wrong values
    # still point inside the correct output sections.
    for i, value in enumerate((head + 26, head + 1, first)):
        damaged = bytearray(data)
        struct.pack_into("<Q", damaged, at(data, middle) + 8 * i, value)
        broken = Path("bad-packed")
        broken.write_bytes(damaged)
        run(ref, "--audit", broken, *inputs, failure="observed bytes")
    return 3


def single_globals():
    # Both providers relocate their own sole global. One has a FILE
    # local, the other has just the null symbol. Check the actual shape
    # so that assembler-generated locals cannot mask a missed shortcut.
    caller = assemble("single-caller", """
        .globl _start
        _start:
            mov single_bare(%rip), %rax
            mov 16(%rax), %edi
            add 8(%rax), %edi
            mov single_file(%rip), %rax
            add 12(%rax), %edi
            add 8(%rax), %edi
            mov $60, %eax
            syscall
    """)
    files = [caller]
    for name, first, bits, payload in [("single_bare", 1, 64, 13), ("single_file", 2, 32, 17)]:
        source = '.file "tiny.c"' if first == 2 else ""
        obj = assemble(name, f"""
            {source}
            .data
            .globl {name}
            {name}:
                .quad {name}
                .reloc ., R_X86_64_SIZE{bits}, {name}
                .zero {bits // 8}
                .long {payload}
            .size {name}, .-{name}
        """)
        data = Path(obj).read_bytes()
        st, _ = symbol_table_header(data)
        off, size, _, boundary = struct.unpack_from("<QQII", data, st + 24)
        require((boundary, size) == (first, 24 * (first + 1)), (obj, boundary, size))
        if first == 2:
            require(struct.unpack_from("<BxH", data, off + 28) == (4, 0xFFF1), (obj, "FILE local"))
        files.append(obj)
    return "single-globals", 13 + 20 + 17 + 16, files, []


def check_single_globals(ref, path, inputs):
    data = Path(path).read_bytes()
    table = symbols(path)
    for name, fmt, size in [("single_bare", "<QQ", 20), ("single_file", "<QI", 16)]:
        address = table[name][0]
        start = at(data, address)
        require(struct.unpack_from(fmt, data, start) == (address, size), (path, name))
        for offset in (0, 8):
            damaged = bytearray(data)
            damaged[start + offset] ^= 1
            broken = Path("bad-single")
            broken.write_bytes(damaged)
            run(ref, "--audit", broken, *inputs, failure="observed bytes")
    return 4


def zero_slots():
    # Keep the absolute outside the group. It wins even if the weak
    # input wins the COMDAT selection. The unused weak definition has
    # no alternative and is discarded with its group in the first link.
    absolute = assemble("zero-absolute", """
        .section .text.first,"axG",@progbits,signature,comdat
        .weak signature
        signature:
            mov $13,%eax
            ret
        .globl abswin
        .type abswin,@object
        .set abswin,0
        .size abswin,23
    """)
    weak = assemble("zero-weak", """
        .section .text.second,"axG",@progbits,signature,comdat
        .weak signature
        signature:
            mov $41,%eax
            ret
        .weak lost_only
        .type lost_only,@object
        lost_only: .long 93
        .size lost_only,4
        .weak abswin
        .type abswin,@object
        abswin: .long 11
        .size abswin,4
        .text
        .globl _start
        _start:
            call signature
            mov %eax,%edi
            lea table(%rip),%rax
            add 0(%rax),%edi
            add 8(%rax),%edi
            add 16(%rax),%edi
            add 24(%rax),%edi
            add 32(%rax),%edi
            add 40(%rax),%edi
            mov $60,%eax
            syscall
        .data
        .globl table
        table:
            .quad abswin+17, abswin
            .reloc ., R_X86_64_SIZE64, abswin+5
            .quad 0
            .reloc ., R_X86_64_SIZE64, abswin
            .quad 0
            .weak missing
            .quad missing+11
            .reloc ., R_X86_64_SIZE64, missing+1
            .quad 0
    """)
    fields = 17 + 0 + 28 + 23 + 11 + 1
    return [
        ("zero-slots-dropped", 13 + fields, [absolute, weak], []),
        ("zero-slots-kept", 41 + fields, [weak, absolute], []),
    ]


def check_zero_slots(ref, case, path, inputs):
    syms = symbols(path)
    require(("lost_only" in syms) == (case == "zero-slots-kept"), (path, syms))
    require(syms["abswin"] == (0, "A") and "missing" not in syms, (path, syms))
    data = Path(path).read_bytes()
    start = at(data, syms["table"][0])
    require(struct.unpack_from("<6Q", data, start) == (17, 0, 28, 23, 11, 1), path)
    # Lose the addend, read the displaced weak size, or borrow
    # the absolute symbol's size for the missing weak reference.
    broken = Path("bad-zero-slot")
    for offset, value in [(0, 0), (24, 4), (40, 24)]:
        damaged = bytearray(data)
        struct.pack_into("<Q", damaged, start + offset, value)
        broken.write_bytes(damaged)
        run(ref, "--audit", broken, *inputs, failure="observed bytes")
    return 3
