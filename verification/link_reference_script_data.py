"""Generated data among real inputs and in a standalone output."""

from pathlib import Path
import struct

from link_reference import named_sections
from link_reference_tools import assemble, at, execute, require, run, symbols


def section(data, name):
    [row] = named_sections(data, name)
    address, offset, size = struct.unpack_from("<QQQ", data, row+16)
    require(struct.unpack_from("<I", data, row+4)[0] == 1, "expected PROGBITS")
    require(offset == at(data, address), "disconnected data command")
    return address, data[offset:offset+size]


def check_data(ref, linkers, gnu):
    main = assemble("data-command", """
        .globl _start
        _start:
            movzbl begin(%rip),%edi
            mov index_ptr(%rip),%rax
            add (%rax),%edi
            add payload(%rip),%edi
            mov $60,%eax
            syscall
        .section .rodata.number,"a"
        .balign 16
        .globl number
        number: .long 35
        .data
        .balign 16
        .globl payload
        payload: .long 5
        .bss
        .globl empty
        empty: .skip 16
    """)
    script = Path("data-commands.ld")
    source = """
    SECTIONS {
      . = 0x450000;
      .boot : { *(.text*) }
      . = ALIGN(4096);
      .numbers : {
        begin = .;
        BYTE(2) SHORT(0xabcd) LONG(0x12345678) QUAD(begin + 7)
        KEEP(*(.rodata*))
        BYTE(0x78)
      }
      . = ALIGN(4096);
      .mixed : {
        SHORT(0x5678)
        *(.data*)
        LONG(SIZEOF(.numbers))
        QUAD(ADDR(.numbers))
      }
      .index : {
        index_ptr = .;
        QUAD(begin + 16)
        QUAD(0x123456789abcdef0)
        LONG(16)
        BYTE(0xff)
      }
      .zero : { KEEP(*(.bss*)) }
    }
    """
    script.write_text(source)
    args = ["--gc-sections", "-T", script, main]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"script-data-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        data = image.read_bytes()
        sym = symbols(image)
        require(not any("ld." in s for s in sym), "internal data label escaped")
        n, ro = section(data, ".numbers")
        m, mixed = section(data, ".mixed")
        p, idx = section(data, ".index")
        require(n == sym["begin"][0] == 0x451000 and m == 0x452000 and p == m+32,
                (linker, "data addresses"))
        require(ro == struct.pack("<BHIQxIB", 2, 0xabcd, 0x12345678, n+7, 35, 0x78),
                (linker, ro))
        require(mixed == struct.pack("<H14xIIQ", 0x5678, 5, len(ro), n), (linker, mixed))
        require(idx == struct.pack("<QQIB", n+16, 0x123456789abcdef0, 16, 0xff), (linker, idx))
        run(ref, "--audit", image, *args)
        run("strip", "-o", "data.stripped", image)
        run(ref, "--audit-stripped", "data.stripped", *args)
    image = Path("script-data-0")
    run(ref, "--check", image, *args)
    data = image.read_bytes()
    for addr in [n, n+1, n+6, n+8, n+20, m+1, m+20, p+4, p+8, p+19, p+20]:
        changed = bytearray(data)
        changed[at(data, addr)] ^= 1
        Path("damaged-data").write_bytes(changed)
        run(ref, "--check", "damaged-data", *args, failure="image does not satisfy")
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, "damaged-data", *args, failure="observed bytes")
    script.write_text(source.replace("0xabcd", "0xabcc"))
    run(ref, "--check", image, *args, failure="image does not satisfy")
    run(ref, "--audit-stripped", image, *args, failure="observed bytes")

    # The header field must describe the final program table. Some
    # producers use the size of an earlier, larger reservation.
    script.write_text(source.replace("QUAD(0x123456789abcdef0)", "QUAD(SIZEOF_HEADERS)"))
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"script-headers-{i}")
        run(*linker, "-o", image, *args)
        data = image.read_bytes()
        headers = 64 + 56*struct.unpack_from("<H", data, 56)[0]
        actual, = struct.unpack_from("<Q", section(data, ".index")[1], 8)
        if i == 0 or linker in gnu:
            require(actual == headers, (linker, actual, headers))
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, image, *args, failure=None if actual == headers else "observed bytes")

    # Signed and truncated words use their low bits.
    script.write_text(source.replace("SHORT(0xabcd)", "SHORT(0x123abcd)")
                      .replace("BYTE(0x78)", "BYTE(0x178)")
                      .replace("QUAD(begin + 7)", "QUAD(.)")
                      .replace("LONG(16)", "LONG(. - index_ptr)")
                      .replace("QUAD(0x123456789abcdef0)", "SQUAD(-2)"))
    for i, linker in enumerate([[ref], *gnu]):
        image = Path(f"script-narrow-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        data = image.read_bytes()
        require(section(data, ".numbers")[1] == ro, "lost narrowing")
        require(section(data, ".index")[1][8:16] == (-2).to_bytes(8, "little", signed=True),
                "lost sign")
        run(ref, "--audit", image, *args)
    for bad in [
        source.replace("BYTE(2)", "BYTE(unknown)"),
        source.replace("KEEP(*(.bss*))", "KEEP(*(.bss*)) LONG(1)"),
        source.replace("QUAD(begin + 16)", "QUAD(1 / 0)"),
        source.replace("SHORT(0xabcd)", "WORD(0xabcd)"),
    ]:
        script.write_text(bad)
        run(ref, "-o", "bad-data", *args, failure="unsupported script")
        require(not Path("bad-data").exists(), "unsupported command wrote an image")
    return 2*len(linkers) + len(gnu)
