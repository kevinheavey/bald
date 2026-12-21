"""Check separate virtual and file cursors across a writable zero-fill tail."""

from pathlib import Path
import struct

from link_reference_tools import assemble, at, execute, require, run, symbols


SCRIPT = """
SECTIONS {
  . = 0x410080;
  .text : { *(.text) }
  . = ALIGN(4096);
  .data : { *(.data) . = . + 13; }
  .bss : { *(.bss) }
  . = ALIGN(4096);
  . = . + 64;
  .rodata : { *(.rodata) }
}
"""


def objects():
    code = assemble("load-code", """
        .globl _start
        _start:
            mov load_ptr(%rip),%rax
            mov (%rax),%edi
            mov load_zero_ptr(%rip),%rax
            add (%rax),%edi
            add load_head(%rip),%edi
            add load_first(%rip),%edi
            mov $60,%eax
            syscall
        .data
        .globl load_head
        load_head: .long 7
        .bss
        .balign 128
        .globl load_first
        load_first: .skip 8193
    """)
    tail = assemble("load-tail", """
        .data
        .balign 32
        .globl load_ptr,load_zero_ptr
        load_ptr: .quad load_tail
        load_zero_ptr: .quad load_zero
        .bss
        .balign 64
        .globl load_zero
        load_zero: .skip 8
        .section .rodata,"a"
        .balign 32
        .globl load_tail
        load_tail: .long 35
    """)
    return code, tail


def check_cursors(ref, linkers, loads):
    script = Path("cursors.ld")
    script.write_text(SCRIPT)
    args = ["-T", script, *objects()]
    rejected = 0
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"cursors-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        run(ref, "--audit", image, *args)
        run("strip", "-o", "stripped", image)
        run(ref, "--audit-stripped", "stripped", *args)

        data = image.read_bytes()
        table = symbols(image)
        head = table["load_head"][0]
        tail = table["load_tail"][0]
        require((head, tail) == (0x411000, 0x414040), (image, head, tail))
        # Two 8-byte pointers after 32-byte alignment, then 13 file bytes.
        # Zero-fill starts at +128 and realigns to 64 after 8193 bytes.
        [(row, size, mem)] = [(row, size, mem) for flags, row, addr, size, mem
                              in loads(data) if flags == 6 and addr == head]
        require((size, mem) == (61, 8392), (image, size, mem))
        require(table["load_first"][0] == head + 128, (image, table))
        require(table["load_zero"][0] == head + mem - 8, (image, table))
        ptr = at(data, head + 32)
        require(struct.unpack_from("<QQ", data, ptr) == (tail, head + mem - 8), (image, ptr))
        if i == 0:
            run(ref, "--check", image, *args)
            require(at(data, tail) == 0x3040, (image, at(data, tail)))

        # The next page in the file skips the zero-fill tail. Using its
        # displacement for the relocated address must fail the audit.
        misplaced = head + at(data, tail) - at(data, head)
        require(misplaced != tail, (image, misplaced))
        for off, value, reason in [
            (ptr, misplaced, "observed bytes"),
            (row + 40, mem - 1, "unmapped zero-fill"),
        ]:
            broken = bytearray(data)
            struct.pack_into("<Q", broken, off, value)
            Path("bad-cursors").write_bytes(broken)
            run(ref, "--audit", "bad-cursors", *args, failure=reason)
            rejected += 1
    return rejected
