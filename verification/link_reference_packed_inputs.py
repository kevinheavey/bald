"""Follow packed, owner-ordered input rows through a declared program table."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


SOURCE = """
MEMORY {
  ROM (rx) : ORIGIN = 4M, LENGTH = 64K
  META (r) : ORIGIN = ORIGIN(ROM) + LENGTH(ROM), LENGTH = 4K
  RAM (rw) : ORIGIN = 0x420000, LENGTH = 8K
}
REGION_ALIAS("EXEC", ROM);
REGION_ALIAS("copy", EXEC);
PHDRS {
  boot PT_LOAD FILEHDR PHDRS FLAGS(5);
  lookup PT_LOAD FLAGS(4);
  data PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .start ORIGIN(copy) + SIZEOF_HEADERS : { *(.text) } >ROM :boot
  .owners : { *(aa) *(bb) } >EXEC :boot
  .table : { entries = .; *(records) } >META :lookup
  .values : { *(.data*) } >RAM :data
  .arena (NOLOAD) : { *(.bss*) } >RAM :data
}
"""


def check_packed_inputs(ref, linkers):
    obj = assemble("ordered-inputs", """
        .globl _start
        _start:
            imul $10,entries(%rip),%edi
            add entries+4(%rip),%edi
            add value(%rip),%edi
            sub copy(%rip),%edi
            add first(%rip),%edi
            add last(%rip),%edi
            mov $60,%eax
            syscall
        .section aa,"ax",@progbits
        .balign 32,0x90
        .globl owner1
        owner1: nop
        .section bb,"ax",@progbits
        .balign 16,0x90
        .globl owner2
        owner2: ret
        .section records,"ao",@progbits,owner2
        .balign 4
        .globl field2
        field2: .long 2
        .section records,"ao",@progbits,owner1
        .balign 4
        .globl field1
        field1: .long 4
        .section .data.a,"aw",@progbits
        .globl value
        value: .long 5
        .section .data.b,"aw",@progbits
        .balign 32
        .globl copy
        copy: .long 5
        .section .bss.a,"aw",@nobits
        .balign 64
        .globl first
        first: .zero 4
        .section .bss.b,"aw",@nobits
        .balign 128
        .globl last
        last: .zero 4
    """)
    tools = list(linkers)
    if lld := shutil.which("ld.lld"):
        tools.append([lld, "-static", "--build-id=none", "-e", "_start"])
    script = Path("ordered-inputs.ld")
    args = ["-T", script, obj]
    previous = None
    edits = 0
    for reverse in (False, True):
        source = SOURCE.replace("*(aa) *(bb)", "*(bb) *(aa)") if reverse else SOURCE
        script.write_text(source)
        for i, tool in enumerate([[ref], *tools]):
            image = Path(f"ordered-{reverse}-{i}")
            run(*tool, "-o", image, *args)
            execute(image, 24 if reverse else 42)
            data = image.read_bytes()
            sym = symbols(image)
            owner, = named_sections(data, ".owners")
            table, = named_sections(data, ".table")
            arena, = named_sections(data, ".arena")
            shoff, = struct.unpack_from("<Q", data, 40)
            require(struct.unpack_from("<I", data, table+40) == ((owner-shoff)//64,), "wrong owner row")
            require(sym["owner1"][0] % 32 == sym["owner2"][0] % 16 == 0, "owner alignment")
            require((sym["copy"][0], sym["first"][0], sym["last"][0]) ==
                    (0x420020, 0x420080, 0x420100), (image, sym))
            values = struct.unpack_from("<II", data, at(data, sym["entries"][0]))
            require(values == ((2, 4) if reverse else (4, 2)), (image, "record order"))
            programs = list(struct.iter_unpack("<II6Q", data[64:64+4*56]))
            require([p[:2] for p in programs] == [(1, 5), (1, 4), (1, 6), (0x6474e551, 6)],
                    (image, programs))
            require(programs[2][5:7] == (36, 260), (image, "zero tail"))
            run(ref, "--audit", image, *args)
            bare = bytearray(data)
            bare[40:48], bare[58:64] = bytes(8), bytes(6)
            Path("ordered-bare").write_bytes(bare)
            run(ref, "--audit-stripped", "ordered-bare", *args)
            if i:
                continue
            run(ref, "--check", image, *args)
            if previous:
                run(ref, "--repair", previous, "-o", "reordered", *args)
                require(Path("reordered").read_bytes() == data, "stale owner order in repaired image")
            previous = image
            value_off = at(data, sym["copy"][0])
            record_off = at(data, sym["entries"][0])
            for pos in [40, 58, 60, owner+48, table+8, table+40, arena+4, arena+16, arena+24,
                        arena+32, arena+48, 64+2*56+32, 64+2*56+40, value_off, record_off]:
                bad = bytearray(data)
                bad[pos] ^= 1
                Path("bad-ordered").write_bytes(bad)
                run(ref, "--check", "bad-ordered", *args, failure="declared layout")
                if pos in (table+8, table+40):
                    run(ref, "--audit", "bad-ordered", *args, failure="link-order")
                    run(ref, "--audit-stripped", "bad-ordered", *args)
                if pos in (value_off, record_off):
                    run(ref, "--audit-stripped", "bad-ordered", *args, failure="observed bytes")
                edits += 1
    return 2*len(tools), edits
