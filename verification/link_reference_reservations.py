"""Dot-only output sections must be writable, sparse and zero filled."""

from pathlib import Path
import struct

from link_reference import named_sections
from link_reference_tools import assemble, at, execute, require, run, symbols


SOURCE = """
SECTIONS {
  .text 0x410000 : { *(.text*) }
  .data 0x420000 : { *(.data*) }
  .arena 0x500000 : {
    lo = .;
    KEEP(*(.absent))
    . = . + 16M;
    top = .;
  }
  .ends (NOLOAD) : {
    . = . + 1;
    mid = .;
    . = ALIGN(4096);
    limit = .;
  }
  capacity = SIZEOF(.arena);
  ASSERT(limit - top == 4096, "rounded size")
}
"""


def check_reservations(ref, linkers, gnu, loads):
    obj = assemble("reserve-code", """
        .globl _start
        _start:
          movzbl lo(%rip),%edi
          movzbl top-1(%rip),%eax
          add %eax,%edi
          movzbl limit-1(%rip),%eax
          add %eax,%edi
          movb $5,top(%rip)
          movzbl mid-1(%rip),%eax
          add %eax,%edi
          add item(%rip),%edi
          mov $60,%eax
          syscall
        .data
        .globl item
        item: .long 37
    """)
    script = Path("reserve.ld")
    script.write_text(SOURCE)
    args = ["-T", script, "--gc-sections", obj]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"reserved-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        run(ref, "--audit", image, *args)
        run("strip", "-s", "-o", "reserved-stripped", image)
        run(ref, "--audit-stripped", "reserved-stripped", *args)
        data = image.read_bytes()
        require(len(data) < 24576, "reservation allocated file bytes")
        table = symbols(image)
        for name, value in [("lo", 0x500000), ("top", 0x1500000), ("mid", 0x1500001),
                            ("limit", 0x1501000), ("capacity", 1 << 24)]:
            require(table[name][0] == value, (image, name, table[name]))
        for name, start, size in [(".arena", 0x500000, 1 << 24), (".ends", 0x1500000, 4096)]:
            [row] = named_sections(data, name)
            kind, flags, address, _, extent = struct.unpack_from("<I4Q", data, row+4)
            require((kind, flags, address, extent) == (8, 3, start, size), (image, name))
            [span] = [load for load in loads(data) if load[2] <= start < load[2]+load[4]]
            perm, _, base, disk, memory = span
            require(perm == 6 and base+disk <= start and start+size <= base+memory, span)
    run(ref, "--check", "reserved-0", *args)
    data = Path("reserved-0").read_bytes()
    [(_, pos, _, _, extent)] = [s for s in loads(data) if s[2] == 0x500000]
    for field, width, value, cause in [
        (40, "Q", extent-1, "unmapped zero-fill"),
        (32, "Q", 1, "unmapped zero-fill"),
        (4, "I", 4, "load permissions"),
    ]:
        bad = bytearray(data)
        struct.pack_into("<"+width, bad, pos+field, value)
        Path("bad-reservation").write_bytes(bad)
        run(ref, "--audit", "bad-reservation", *args, failure=cause)
        run(ref, "--audit-stripped", "bad-reservation", *args, failure="load map")

    # GNU can keep a zero-size row here. The reference omits it,
    # including its potential LOAD from the final SIZEOF_HEADERS.
    script.write_text(SOURCE.replace("*(.data*)", "*(.data*) LONG(SIZEOF_HEADERS)").replace(
        "  capacity =", """  .unused 0x1600000 : { . = ALIGN(4096); }
  high = ADDR(.unused);
  capacity ="""))
    for i, linker in enumerate([[ref], *gnu]):
        image = Path(f"no-reservation-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        data = image.read_bytes()
        size, stride, count = struct.unpack_from("<3H", data, 52)
        require(struct.unpack_from("<I", data, at(data, 0x420004))[0] == size+stride*count,
                (image, "wrong header size"))
        require(symbols(image)["high"][0] == 0x1600000, "wrong empty section address")
        if i == 0:
            require(not list(named_sections(data, ".unused")), "no-op emitted storage")
            run(ref, "--check", image, *args)
        run(ref, "--audit", image, *args)

    for invalid in [SOURCE.replace(".data 0x420000 :", ".data 0x420000 (NOLOAD) :"),
                    SOURCE.replace("mid = .;", "mid = .; BYTE(0)")]:
        script.write_text(invalid)
        run(ref, "-o", "invalid-noload", *args, failure="unsupported script")
        require(not Path("invalid-noload").exists(), "NOLOAD discarded initialized data")

    # No definitions or data words are needed to reserve storage.
    plain = assemble("reserve-plain", ".global _start\n_start: mov $42,%edi; mov $60,%eax; syscall")
    text = "SECTIONS { .text 0x410000 : { *(.text) } .pad 0x420000 : { . = . + SIZEOF_HEADERS; } }"
    script.write_text(text)
    args = ["-T", script, plain]
    run(ref, "-o", "reserve-headers", *args)
    run(ref, "--check", "reserve-headers", *args)
    data = Path("reserve-headers").read_bytes()
    [row] = named_sections(data, ".pad")
    require(struct.unpack_from("<Q", data, row+32)[0] == 64+56*4, "reservation header count")
    for invalid in [". - 1", ". + 0x800000000000", ". + (1 / 0)"]:
        script.write_text(text.replace(". + SIZEOF_HEADERS", invalid))
        run(ref, "-o", "invalid-reservation", *args, failure="unsupported script")
        require(not Path("invalid-reservation").exists(), "invalid reservation published")
    return len(linkers) + len(gnu)
