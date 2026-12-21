"""Exercise lazy script expressions using real relocations and final extents."""

from pathlib import Path
import struct

from link_reference import named_sections
from link_reference_tools import assemble, at, execute, require, run, symbols


SOURCE = """
SECTIONS {
  .text origin_text : { *(.text*) }
  .seed 0x420000 : { *(.data.seed) }
  by_table = ADDR(.data);
  count = SIZEOF(.data);
  before = DEFINED(later);
  early = ABSOLUTE(alias) + 1;
  alias = ABSOLUTE(later);
  ASSERT(SIZEOF(.data) == 4, "future section")
  .pointers : {
    ptr = .;
    QUAD(ADDR(.data))
    QUAD(item)
    QUAD(later)
    LONG(SIZEOF(.pointers))
  }
  .data 0x430000 : {
    KEEP(*(.data.item))
    later = .;
  }
  after = DEFINED(later);
  origin_text = initial + 0x10000;
  initial = 0x400000;
}
"""


def check_forward(ref, linkers):
    obj = assemble("forward", """
        .globl _start
        _start:
          mov ptr+8(%rip),%rax
          mov (%rax),%edi
          add seed(%rip),%edi
          add ptr+24(%rip),%edi
          mov $60,%eax
          syscall
        .section .data.seed,"aw"
        .globl seed
        seed: .long 3
        .section .data.item,"aw"
        .globl item
        item: .long 11
    """)
    script = Path("forward.ld")
    script.write_text(SOURCE)
    args = ["-T", script, "--gc-sections", obj]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"forward-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        table = symbols(image)
        for name, n in [("count", 4), ("before", 0), ("after", 1), ("early", 0x430005),
                        ("alias", 0x430004), ("later", 0x430004), ("by_table", 0x430000),
                        ("origin_text", 0x410000), ("item", 0x430000), ("ptr", 0x420004)]:
            require(table[name][0] == n, (image, name, table[name]))
        data = image.read_bytes()
        [row] = named_sections(data, ".pointers")
        require(struct.unpack_from("<Q", data, row+32)[0] == 28, "self size")
        values = struct.unpack_from("<3QI", data, at(data, 0x420004))
        require(values == (0x430000, 0x430000, 0x430004, 28), (image, values))
        run(ref, "--audit", image, *args)
        run("strip", "-s", "-o", "forward-stripped", image)
        run(ref, "--audit-stripped", "forward-stripped", *args)
    run(ref, "--check", "forward-0", *args)
    data = Path("forward-0").read_bytes()
    for pos in (0, 8, 16, 24):
        bad = bytearray(data)
        bad[at(data, 0x420004)+pos] ^= 1
        Path("forward-bad").write_bytes(bad)
        for mode in ("--audit", "--audit-stripped"):
            run(ref, mode, "forward-bad", *args, failure="observed bytes")

    for invalid in [
        SOURCE.replace("alias = ABSOLUTE(later)", "alias = early"),
        SOURCE.replace("initial = 0x400000", "initial = origin_text"),
        SOURCE.replace("alias = ABSOLUTE(later)", "alias = alias"),
        SOURCE.replace("SIZEOF(.data) == 4", "SIZEOF(.data) == 5"),
        SOURCE.replace("QUAD(item)", "QUAD(ADDR(.absent))"),
        SOURCE.replace("later = .;", "later = early;"),
        SOURCE.replace("later = .;", "later = 0; later = .;"),
        SOURCE.replace("ptr = .;", ". = . + SIZEOF(.pointers); ptr = .;"),
    ]:
        script.write_text(invalid)
        run(ref, "-o", "failed-forward", *args, failure="unsupported script")
        require(not Path("failed-forward").exists(), "unresolved reference published")
    return len(linkers)
