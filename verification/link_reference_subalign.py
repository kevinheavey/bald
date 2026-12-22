"""GNU SUBALIGN changes placement after selection and sorting."""

from pathlib import Path
import struct

from link_reference_phdr import without_sections
from link_reference_script_data import section
from link_reference_tools import assemble, execute, named_sections, require, run, symbols


def check_subalign(ref, gnu):
    obj = assemble("subalign-data", """
        .globl _start, first, second, early, last
        _start:
            movzbl first(%rip),%edi
            add second(%rip),%edi
            add last(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.one,"aw",@progbits
        .balign 16
        first: .byte 17
        .section .data.two,"aw",@progbits
        .balign 32
        second: .long 25
        .section .bss.one,"aw",@nobits
        .balign 32
        early: .skip 1
        .section .bss.two,"aw",@nobits
        .balign 8
        last: .skip 4
    """)
    script = Path("subalign.ld")
    args = ["-T", script, obj]
    external = changes = 0
    normal = "*(.data.*)"
    template = """
      SECTIONS {
        .text 0x410000 : { *(.text) }
        .packed START : ATTR { INPUTS } =0xaabb
        .space 0x430000 (NOLOAD) : SUBALIGN(4) { *(.bss.*) }
      }
    """
    declared = ("PHDRS { rx PT_LOAD FLAGS(5); rw PT_LOAD FLAGS(6); }" +
                template.replace("*(.text) }", "*(.text) } :rx")
                .replace("} =", "} :rw =").replace("*(.bss.*) }", "*(.bss.*) } :rw"))

    def fill(count):
        return (bytes.fromhex("aabb") * count)[:count]

    for n, (src, start, attr, inputs, addr, align, at_first, at_second) in enumerate([
        (template, "0x420000", "SUBALIGN(0)", normal, 0x420000, 1, 0, 1),
        (template, "0x420000", "SUBALIGN(3)", normal, 0x420000, 4, 0, 4),
        (template, "0x420000", "SUBALIGN(1 << 6)", normal, 0x420000, 64, 0, 64),
        (template, "0x420001", "ALIGN(64) SUBALIGN(4)", normal, 0x420040, 4, 0, 4),
        (template, "0x420000", "SUBALIGN(4)", "*(SORT_BY_ALIGNMENT(.data.*))",
         0x420000, 4, 4, 0),
        (template, "0x420000", "SUBALIGN(8)", "BYTE(0x99) BYTE(0x77) " + normal,
         0x420000, 8, 8, 16),
        (declared, "0x420000", "SUBALIGN(2)", normal, 0x420000, 2, 0, 2),
    ]):
        source = src.replace("START", start).replace("ATTR", attr).replace("INPUTS", inputs)
        script.write_text(source)
        first = bytes([17])
        second = (25).to_bytes(4, "little")
        if at_second == 0:
            expected = second + first
        else:
            prefix = bytes.fromhex("9977") + fill(at_first-2) if at_first else b""
            expected = prefix + first + fill(at_second-at_first-1) + second
        for i, tool in enumerate([[ref], *gnu]):
            image = Path(f"subalign-{n}-{i}")
            run(*tool, "-o", image, *args)
            execute(image, 42)
            raw = image.read_bytes()
            [row] = named_sections(raw, ".packed")
            # GNU ld 2.42 packs the inputs alike, but its sh_addralign also
            # covers their own alignment, 32 in both sections, and ALIGN.
            def alignment(row, wanted, own):
                found = struct.unpack_from("<Q", raw, row+48)[0]
                return found == wanted or tool[0] == "ld.bfd" and found == max(wanted, own)
            require(alignment(row, align, 64 if attr.startswith("ALIGN(64)") else 32),
                    (image, "sh_addralign"))
            require(section(raw, ".packed") == (addr, expected), (image, section(raw, ".packed")))
            table = symbols(image)
            for name, value in [("first", addr+at_first), ("second", addr+at_second),
                                ("early", 0x430000), ("last", 0x430004)]:
                require(table[name][0] == value, (image, name, table[name]))
            [bss] = named_sections(raw, ".space")
            require(struct.unpack_from("<I", raw, bss+4)[0] == 8 and
                    struct.unpack_from("<Q", raw, bss+32)[0] == 8 and
                    alignment(bss, 4, 32), "SUBALIGN NOBITS")
            run(ref, "--audit", image, *args)
            run(ref, "--audit-stripped", without_sections(raw), *args)
            if i:
                external += 1
            else:
                run(ref, "--check", image, *args)
        if inputs == normal:
            # A different alignment changes both the addresses and the
            # relocated references. Even the stripped image must be rejected.
            script.write_text(source.replace(attr, attr.split("SUBALIGN")[0] + "SUBALIGN(8)", 1))
            old = Path(f"subalign-{n}-0")
            run(ref, "--audit", old, *args, failure="load map")
            run(ref, "--audit-stripped", without_sections(old.read_bytes()), *args, failure="load map")
            changed = Path(f"subalign-new-{n}")
            run(ref, "-o", changed, *args)
            repaired = Path(f"subalign-repair-{n}")
            run(ref, "--repair", old, "-o", repaired, *args)
            require(repaired.read_bytes() == changed.read_bytes() != old.read_bytes(), "SUBALIGN repair")
            execute(repaired, 42)
            changes += 1
    for invalid in ["SUBALIGN()", "SUBALIGN(undefined)", "SUBALIGN(1 / 0)",
                    "SUBALIGN(1 << 47)", "SUBALIGN(4) SUBALIGN(8)"]:
        script.write_text(template.replace("START", "0x420000").replace("ATTR", invalid)
                          .replace("INPUTS", normal))
        run(ref, "-o", "bad-subalign", *args, failure="unsupported script")
    # These inputs have independent alignment contracts. An identical
    # override is harmless, but a smaller one must not weaken them.
    fixed = assemble("fixed-subalign", """
        .globl _start
        _start: mov $60,%eax; mov $42,%edi; syscall
        .section .init_array,"aw",@init_array
        .balign 8
        .quad _start
        .comm spare,8,32
    """)
    for array, common in [(8, 32), (4, 32), (8, 1)]:
        script.write_text(f"""SECTIONS {{
            .text 0x410000 : {{ *(.text) }}
            .init_array 0x420000 : SUBALIGN({array}) {{ KEEP(*(.init_array)) }}
            .bss 0x430000 (NOLOAD) : SUBALIGN({common}) {{ *(COMMON) }}
        }}""")
        image = Path(f"fixed-subalign-{array}-{common}")
        if (array, common) == (8, 32):
            run(ref, "-o", image, "-T", script, fixed)
            execute(image, 42)
            run(ref, "--audit", image, "-T", script, fixed)
        else:
            run(ref, "-o", image, "-T", script, fixed, failure="unsupported script")
    return external, changes
