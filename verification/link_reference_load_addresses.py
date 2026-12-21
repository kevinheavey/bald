"""GNU load cursors and AT expressions across packing, writing and replay."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, at, execute, require, run, symbols


ENTRY = """
.globl _start
.text
_start:
  mov x(%rip),%edi
  add y(%rip),%edi
  add z(%rip),%edi
  mov $60,%eax
  syscall
.balign 32,0x90
.section .data.a,"aw"
.balign 16
.globl x
x: .long 35
.section .data.b,"aw"
.balign 8
.globl y
y: .quad 7
.section .bss.extra,"aw",@nobits
.balign 8
.globl z
z: .zero 32
"""

LABELS = """
  lx = LOADADDR(.x);
  ly = LOADADDR(.y);
  lz = LOADADDR(.z);
  ASSERT(ADDR(.x) != LOADADDR(.x), "data was not relocated")
}
"""

EXPLICIT = """
SECTIONS {
  .text 0x410000 : { *(.text*) }
  .x 0x510000 : AT(LOADADDR(.text) + SIZEOF(.text)) { *(.data .data.a) LONG(LOADADDR(.x)) }
  .y : { *(.data.b) }
  .z (NOLOAD) : { *(.bss*) }
""" + LABELS

ROM = """
MEMORY {
  ROM (rx) : ORIGIN = 0x410000, LENGTH = 80
  RAM (rw) : ORIGIN = 0x510000, LENGTH = 48
}
SECTIONS {
  .text : { *(.text*) } >ROM
  .x : { *(.data .data.a) LONG(LOADADDR(.x)) } >RAM AT>ROM
  .y : { *(.data.b) } >RAM AT>ROM
  .z (NOLOAD) : { *(.bss*) } >RAM AT>ROM
""" + LABELS


def script_headers(source):
    phdrs = "PHDRS { code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); }\n"
    return source.replace("SECTIONS", phdrs + "SECTIONS").replace(
        "} >ROM", "} >ROM :code").replace("} >RAM AT>ROM", "} >RAM AT>ROM :data")


def bare(data):
    raw = bytearray(data)
    raw[40:48] = bytes(8)
    raw[58:64] = bytes(6)
    path = Path("lma-bare")
    path.write_bytes(raw)
    return path


def check_load_addresses(ref, linkers, gnu, loads):
    family = [*linkers]
    if lld := shutil.which("ld.lld"):
        family.append([lld, "--build-id=none", "-e", "_start", "-static"])
    obj = assemble("lma", ENTRY)
    script = Path("lma.ld")
    count = 0

    def compare(source, tools, expected=(0x410020, 0x410028, 0x410030), inputs=(obj,)):
        nonlocal count
        script.write_text(source)
        args = ["-T", script, *inputs]
        for i, tool in enumerate([[ref], *tools]):
            out = Path(f"rom-{count}-{i}")
            run(*tool, "-o", out, *args)
            execute(out, 42)
            table = symbols(out)
            data = out.read_bytes()
            require([table[k][0] for k in "xyz"] == [0x510000, 0x510008, 0x510010], (tool, table))
            require([table["l"+k] for k in "xyz"] == [(a, "A") for a in expected], (tool, table))
            require(struct.unpack_from("<I", data, at(data, 0x510004))[0] == expected[0],
                    (tool, "stored LMA"))
            writable = [row for row in loads(data) if row[0] == 6]
            for addr, physical in zip([0x510000, 0x510008, 0x510010], expected):
                [(_, pos, start, _, _)] = [row for row in writable if row[2] <= addr < row[2]+row[4]]
                require(struct.unpack_from("<Q", data, pos+24)[0]+addr-start == physical,
                        (tool, addr, physical, writable))
            if i == 0:
                run(ref, "--check", out, *args)
                wrong = bytearray(data)
                struct.pack_into("<Q", wrong, writable[0][1]+24, 0x510000)
                Path("lma-damaged").write_bytes(wrong)
                run(ref, "--check", "lma-damaged", *args, failure="layout")
                run(ref, "--audit", "lma-damaged", *args, failure="load map")
                run(ref, "--audit-stripped", bare(wrong), *args, failure="load map")
            run(ref, "--audit", out, *args)
            run(ref, "--audit-stripped", bare(data), *args)
        count += len(tools)
        return args

    compare(EXPLICIT, family)
    compare(ROM, family)
    empty = EXPLICIT.replace("lx =", """.empty : AT(0x480000) { *(.absent) }
  ASSERT(LOADADDR(.empty) == 0x480000, "lost empty load address")
  lx =""")
    compare(empty, family)
    # ADDR is known at the start of an output. SIZEOF must come from
    # the final placement, never a provisional empty section.
    compare(EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "ADDR(.x) - 0xfffe0"), gnu)
    compare(EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "0x410018 + SIZEOF(.x)"), gnu)
    compare(script_headers(ROM), family)
    # Both the initial VMA and the copy address share a single cursor
    # with subsequent outputs using the original bank names.
    for original in (ROM, script_headers(ROM)):
        aliases = original.replace("SECTIONS", """
        REGION_ALIAS("FLASH", ROM);
        REGION_ALIAS("LOAD", FLASH);
        REGION_ALIAS("WORK", RAM);
        SECTIONS""").replace(">RAM AT>ROM", ">WORK AT>LOAD", 1)
        compare(aliases, family)
    # NOLOAD consumes no space in the ROM in GNU mode. The GNU cursor
    # can be inherited by following outputs in the same virtual region.
    compare(ROM.replace("LENGTH = 80", "LENGTH = 48"), gnu)
    compare(ROM.replace("AT>ROM", "", 3).replace(">RAM", ">RAM AT>ROM", 1), gnu)
    # GNU uses the current load cursor even when it is unaligned.
    short = assemble("lma-short", ENTRY.replace(".balign 32,0x90", ".space 1"))
    compare(ROM, gnu, (0x41001a, 0x410022, 0x41002a), (short,))
    # Keep the virtual addresses contiguous and split the LOAD at .y.
    # Both file mappings cover the same page, with distinct p_paddr bases.
    split = EXPLICIT.replace(".y : {", ".y : AT(0x490000) {")
    args = compare(split, family, (0x410020, 0x490000, 0x490008))
    script.write_text(EXPLICIT)
    run(ref, "--audit-stripped", "lma-bare", *args, failure="uncaught exception")
    for i, source in enumerate([EXPLICIT, script_headers(ROM)]):
        before, clean, fixed = [Path(f"lma-{key}-{i}") for key in ("before", "clean", "fixed")]
        script.write_text(source)
        run(ref, "-o", before, *args)
        script.write_text(source.replace("LOADADDR(.text)", "0x420000").replace(
            "0x410000, LENGTH", "0x420000, LENGTH"))
        run(ref, "-o", clean, *args)
        run(ref, "--repair", before, "-o", fixed, *args)
        require(before.read_bytes() != clean.read_bytes() == fixed.read_bytes(), "stale LMA")
        execute(fixed, 42)
    for source in [
        ROM.replace("LENGTH = 80", "LENGTH = 47"),
        ROM.replace("LENGTH = 48", "LENGTH = 47"),
        ROM.replace("AT>ROM", "AT>unknown"),
        ROM.replace(".x :", ".x : AT(0x420000)"),
        EXPLICIT.replace(".y :", ".y : AT(LOADADDR(.x))"),
        EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "ADDR(.text)"),
        EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "0xfffffffffffffffc"),
        EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "undefined_load"),
        EXPLICIT.replace("LOADADDR(.text) + SIZEOF(.text)", "LOADADDR(.x) + 4"),
        script_headers(ROM).replace("data PT_LOAD", "data PT_LOAD AT(0x444444)"),
    ]:
        script.write_text(source)
        run(ref, "-o", "bad-lma", *args, failure="uncaught exception")
        require(not Path("bad-lma").exists(), source)
    return count
