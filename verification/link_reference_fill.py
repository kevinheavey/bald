"""Script fill patterns in both automatic and declared loads."""

from pathlib import Path
import struct

from link_reference_phdr import without_sections
from link_reference_script_data import section
from link_reference_tools import assemble, at, execute, named_sections, require, run


def check_fill(ref, gnu):
    obj = assemble("pattern-data", """
        .globl _start, first, second
        _start:
            movzbl first(%rip),%edi
            add second(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.first,"aw",@progbits
        .balign 16
        first: .byte 17
        .section .data.second,"aw",@progbits
        .balign 16
        second: .long 25
    """)
    script = Path("pattern-data.ld")
    args = ["-T", script, obj]
    external = changes = 0
    body = """
      SECTIONS {
        .text 0x410000 : { *(.text) }
        .data 0x420000 : {
          . += 3;
          *(.data.first)
          FILL(0x123)
          . += 3;
          . += 3;
          FILL(0x102 + 1)
          *(.data.second)
          FILL(0x010203040506070809)
          . += 12;
        } =0x000abc
        stop = .;
      }
    """
    # Every dot advance starts afresh. So does the implicit rounding
    # immediately after the three-byte leading advance.
    expected = (bytes.fromhex("000abc") + (bytes.fromhex("000abc")*5)[:13] +
                bytes.fromhex("11 012301 012301 00000103 00000103 00 19000000 "
                              "010203040506070809 010203"))
    declared = ("PHDRS { code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }" +
                body.replace("*(.text) }", "*(.text) } :code").replace("} =", "} :data ="))
    for n, src in enumerate([body, declared]):
        script.write_text(src)
        for i, tool in enumerate([[ref], *gnu]):
            image = Path(f"filled-{n}-{i}")
            run(*tool, "-o", image, *args)
            execute(image, 42)
            raw = image.read_bytes()
            addr, data = section(raw, ".data")
            require(addr == 0x420000 and data == expected, (tool, addr, data.hex()))
            run(ref, "--audit", image, *args)
            run(ref, "--audit-stripped", without_sections(raw), *args)
            if i:
                external += 1
                continue
            run(ref, "--check", image, *args)
            for k in [1, 3, 17, 21, 30, 47]:
                bad = bytearray(raw)
                bad[at(raw, addr+k)] ^= 1
                Path("wrong-fill").write_bytes(bad)
                run(ref, "--check", "wrong-fill", *args, failure="image does not satisfy")
                run(ref, "--audit", "wrong-fill", *args, failure="load map")
                run(ref, "--audit-stripped", without_sections(bad), *args, failure="load map")
                repaired = Path(f"repair-fill-{n}-{k}")
                run(ref, "--repair", "wrong-fill", "-o", repaired, *args)
                require(repaired.read_bytes() == raw, (n, k, "fill repair"))
                changes += 1
        script.write_text(src.replace("0x123)", "0x9999)"))
        changed = Path(f"new-fill-{n}")
        run(ref, "-o", changed, *args)
        repaired = Path(f"replayed-fill-{n}")
        run(ref, "--repair", f"filled-{n}-0", "-o", repaired, *args)
        require(repaired.read_bytes() == changed.read_bytes() != Path(f"filled-{n}-0").read_bytes(),
                "script edit did not change the fill")
    for i, (expr, word) in enumerate([
        ("0x00", "00"), ("4660", "00001234"), ("+(0x12)", "12"),
        ("0x12 + 3", "00000015"), ("0x010203040506", "010203040506"),
    ]):
        script.write_text("SECTIONS { .text 0x410000 : { *(.text) } .data 0x420000 : { "
                          "*(.data.first) *(.data.second) } =" + expr + " after = .; }")
        for j, tool in enumerate([[ref], *gnu]):
            out = Path(f"trailer-{i}-{j}")
            run(*tool, "-o", out, *args)
            execute(out, 42)
            _, data = section(out.read_bytes(), ".data")
            require(data[1:16] == (bytes.fromhex(word)*15)[:15], (expr, tool, data.hex()))
            run(ref, "--audit-stripped", without_sections(out.read_bytes()), *args)
            external += int(j != 0)
    for bad in ["FILL()", "FILL(0xZZ)", "FILL(unknown)", "FILL(1 / 0)", "FILL(SIZEOF_HEADERS)"]:
        script.write_text(body.replace("FILL(0x123)", bad))
        run(ref, "-o", "bad-fill", *args, failure="unsupported script")
    obj = assemble("fill-storage", """
        .globl _start, aa, bb
        _start:
            movzbl aa(%rip), %edi
            add bb(%rip), %edi
            mov $60,%eax
            syscall
        .section .data.on,"aw",@progbits
        .balign 8
        aa: .long 42
        .section .bss.off,"aw",@nobits
        .balign 16
        bb: .skip 4
    """)
    script.write_text("""
      SECTIONS {
        .text 0x410000 : { *(.text) }
        .mixed 0x420000 : {
          BYTE(0x51) FILL(0x12ab) . += 2; *(.data.on) . += 3; SHORT(0x7d12)
        } =0x13
        .storage 0x430000 (NOLOAD) : {
          FILL(0xde) . += 5; *(.bss.off) . += 32;
        } =0x1245
      }
    """)
    args = ["-T", script, obj]
    for i, tool in enumerate([[ref], *gnu]):
        image = Path(f"mixed-fill-{i}")
        run(*tool, "-o", image, *args)
        execute(image, 42)
        raw = image.read_bytes()
        _, data = section(raw, ".mixed")
        require(data == bytes.fromhex("51 12ab 12ab12ab12 2a000000 12ab12 127d"), data.hex())
        [row] = named_sections(raw, ".storage")
        require(struct.unpack_from("<I", raw, row+4)[0] == 8 and
                struct.unpack_from("<Q", raw, row+32)[0] == 52, "file-backed NOBITS fill")
        run(ref, "--audit", image, *args)
        run(ref, "--audit-stripped", without_sections(raw), *args)
        external += int(i != 0)
    return external, changes
