"""Check nonallocating script bodies and ASSERT commands at both scopes."""

from pathlib import Path
import struct

from link_reference import named_sections
from link_reference_script_symbols import symbol_offset
from link_reference_tools import assemble, execute, require, run, symbols


EMPTY = """
SECTIONS {
  .text 0x410000 : { *(.text*) }
  ASSERT(SIZEOF(.text) > 0, "program missing")
  . = 0x420000;
  .missing : {
    begin = .;
    KEEP(*(.not_here))
    finish = .;
    ASSERT(begin == finish, "expected empty");
  }
  extent = SIZEOF(.missing);
  alignment = ALIGNOF(.missing);
  address = ADDR(.missing);
  ASSERT(finish == begin, "range")
  .data : { *(.data) }
  ASSERT(ADDR(.data) == address, "unexpected padding")
}
"""


def check_empty(ref, linkers):
    obj = assemble("optional-range", """
        .text
        .globl _start
        _start:
          mov $finish,%rax
          sub $begin,%rax
          add item(%rip),%eax
          mov %eax,%edi
          mov $60,%eax
          syscall
        .data
        .globl item
        item: .long 42
    """)
    script = Path("optional.ld")
    script.write_text(EMPTY)
    args = ["-T", script, "--gc-sections", obj]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"optional-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        run(ref, "--audit", image, *args)
        run("strip", "-s", "-o", "optional-stripped", image)
        run(ref, "--audit-stripped", "optional-stripped", *args)
        table = symbols(image)
        for name, value in [("begin", 0x420000), ("finish", 0x420000), ("item", 0x420000),
                            ("extent", 0), ("alignment", 1), ("address", 0x420000)]:
            require(table[name][0] == value, (image, name, table[name]))
        data = image.read_bytes()
        empty = list(named_sections(data, ".missing"))
        if i == 0:
            run(ref, "--check", image, *args)
            require(not empty, "empty section consumed a row")
        bad = bytearray(data)
        if empty:
            # A producer may preserve a zero-size output. A nonzero
            # replacement cannot justify the omitted section's label.
            struct.pack_into("<Q", bad, empty[0]+32, 1)
        else:
            struct.pack_into("<H", bad, symbol_offset(data, "begin")+6, 1)
        Path("wrong-owner").write_bytes(bad)
        run(ref, "--audit", "wrong-owner", *args, failure="wrong script symbol section")

    for invalid in [
        EMPTY.replace("SIZEOF(.text) > 0", "SIZEOF(.text) < 1"),
        EMPTY.replace("begin == finish", "begin != finish"),
        EMPTY.replace("finish == begin", "finish != begin"),
        EMPTY.replace("ADDR(.data) == address", "ADDR(.data) != address"),
        EMPTY.replace("finish == begin", "1 / 0"),
    ]:
        script.write_text(invalid)
        run(ref, "-o", "asserted", *args, failure="unsupported script")
        require(not Path("asserted").exists(), "failed assertion published output")

    # With no script definitions, the link still evaluates every test.
    plain = assemble("only-assert", ".global _start\n_start: mov $42,%edi; mov $60,%eax; syscall")
    for value in (0, 1):
        script.write_text(f"""
            SECTIONS {{
              ASSERT(1, "true")
              .text 0x410000 : {{ *(.text) }}
              .optional : {{ *(.none) ASSERT({value}, "no inputs"); }}
              ASSERT(SIZEOF(.optional) == 0, "empty")
            }}
        """)
        args = ["-T", script, plain]
        if value == 0:
            run(ref, "-o", "asserted", *args, failure="unsupported script")
            require(not Path("asserted").exists(), "skipped empty ASSERT")
        else:
            run(ref, "-o", "only-assert", *args)
            run(ref, "--check", "only-assert", *args)
            execute(Path("only-assert"), 42)
    return len(linkers)
