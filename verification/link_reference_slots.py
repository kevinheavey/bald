"""Exercise the eager file-symbol arrays on a fresh static link."""

from pathlib import Path

from link_reference_tools import assemble, require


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
            mov $60, %eax
            syscall
        .section .rodata
        .local slot_values
        slot_values:
            .quad local_byte, slot_last, slot_missing, slot_head, slot_zero
            .reloc ., R_X86_64_SIZE64, slot_zero
            .quad 0, slot_copy, slot_high, slot_low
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
        .set slot_zero, 0
        .size slot_zero, 7
        slot_last: .long 19
        .global slot_high, slot_low
        .set slot_high, 0x7f000000
        .set slot_low, 0x7effffff
    """)
    return "eager-symbols", 2 * (3 + 19) + 11 + 7 + 11 + 1, [caller, provider], []
