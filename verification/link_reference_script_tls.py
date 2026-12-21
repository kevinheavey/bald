"""Link scripted local-exec TLS with packed ordinary and thread-local sections."""

from pathlib import Path
import struct

from link_reference import assemble, at, execute, named_sections, require, run, symbols
from link_reference_frame_audit import audit, without_sections
from link_reference_tls import damage, inspect, rows, tls_header


SCRIPT = """
SECTIONS {
  . = 0x410000 + SIZEOF_HEADERS;
  .boot : { *(.text*) }
  . = 0x420000;
  .data : { KEEP(*(.data*)) }
  .tdata 0x421004 : { *(SORT_BY_NAME(.tdata.*)) }
  .tbss : { *(.tbss*) }
  . = 0x430000;
  .bss : { *(.bss*) }
}
"""


def check_block(image, expected, addr):
    data = image.read_bytes()
    fields = inspect(data, expected, reference=False)
    pos, start, size, length, _ = tls_header(data, reference=False)
    count, = struct.unpack_from("<H", data, 56)
    entry, = struct.unpack_from("<Q", data, 24)
    require(entry == 0x410000 + 64 + 56*count, (image, "SIZEOF_HEADERS", entry, count))
    base, = struct.unpack_from("<Q", data, pos+16)
    align = expected["y"][1]
    require(base == addr and size == 8 and length == (addr+size+align-1)//align*align+4-addr,
            (image, "TLS bounds", base, size, length))
    offsets = {name: value for name, kind, _, value, _, _ in rows(data) if kind == 6}
    require(offsets == {"x": 0, "z": 4, "y": length-4}, (image, offsets))
    require(struct.unpack_from("<II", data, start) == (16, 26), (image, "sorted initializers"))
    [ini] = named_sections(data, ".tdata")
    [zero] = named_sections(data, ".tbss")
    return [*fields, start+4, ini+8, zero+4, zero+48]


def check_script_tls(ref, bald, start):
    variables = assemble("script-vars", """
        .section .tdata.z,"awT",@progbits
        .balign 4
        .globl z
        .type z,@tls_object
        z: .long 26
        .size z,4
        .section .tdata.x,"awT",@progbits
        .balign 4
        .globl x
        .type x,@tls_object
        x: .long 16
        .size x,4
        .section .tbss.y,"awT",@nobits
        .balign 8192
        .globl y
        .type y,@tls_object
        y: .skip 4
        .size y,4
        .section .tdata.dead,"awT",@progbits
        .long 99
    """)
    test = assemble("script-test", """
        .globl test
        test:
          mov %fs:x@tpoff,%eax
          add %fs:z@tpoff,%eax
          add %fs:y@tpoff,%eax
          incl %fs:y@tpoff
          ret
        .section .data.meta,"aw",@progbits
        .globl guard
        guard: .long 9
    """)
    run("ar", "rcs", "tls.a", variables)
    script = Path("tls.ld")
    args = ["--gc-sections", "-e", "_start", "-T", script, start, test, "tls.a"]
    expected = {"x": (16, 4), "z": (26, 4), "y": (0, 8192)}
    # The first template shares a LOAD with .data. The second starts a
    # new one and needs an extra page in the file for its 8 KiB residue.
    for i, addr in enumerate((0x421004, 0x424004)):
        script.write_text(SCRIPT.replace("0x421004", hex(addr)))
        image = Path(f"tls-{i}")
        run(ref, "-o", image, *args)
        run(ref, "--check", image, *args)
        execute(image, 42)
        fields = check_block(image, expected, addr)
        audit(ref, image, args)
        # Section metadata can be omitted. The logical audit checks
        # loads, template fields, STT_TLS and both initializer words.
        damage(ref, args, image.read_bytes(), fields[:-3], check_audit=True)
        damage(ref, args, image.read_bytes(), fields[-3:])
        for j, linker in enumerate([["ld.bfd"]] + ([[bald, "--flavor", "ld.bfd"]] if bald else [])):
            other = Path(f"tls-{i}-{j}")
            run(*linker, "-static", "-o", other, *args)
            execute(other, 42)
            check_block(other, expected, addr)
            audit(ref, other, args)
        # The marker is retained solely by KEEP. Its location must be
        # recovered from the script when all symbols are absent.
        script.write_text(SCRIPT.replace("0x421004", hex(addr)).replace("0x420000", "0x420010"))
        run(ref, "--audit-stripped", image, *args, failure="uncaught exception")

    # The output attribute raises the template requirement beyond
    # the largest input alignment, even in a sectionless audit.
    script.write_text(SCRIPT.replace("0x421004 :", "0x424000 : ALIGN(16384)"))
    for i, linker in enumerate([[ref], ["ld.bfd", "-static"]] +
                               ([[bald, "--flavor", "ld.bfd", "-static"]] if bald else [])):
        aligned = Path(f"template-align-{i}")
        run(*linker, "-o", aligned, *args)
        execute(aligned, 42)
        check_block(aligned, expected | {"x": (16, 16384)}, 0x424000)
        audit(ref, aligned, args)
        if not i:
            run(ref, "--check", aligned, *args)
            damaged = bytearray(without_sections(aligned.read_bytes()))
            pos, *_ = tls_header(damaged, reference=False)
            struct.pack_into("<Q", damaged, pos+48, 8192)
            Path("stale-template-align").write_bytes(damaged)
            run(ref, "--audit-stripped", "stale-template-align", *args, failure="uncaught exception")

    # PT_TLS and the LOAD supplying its initializer have their own
    # physical addresses. Moving either one must invalidate the replay.
    script.write_text(SCRIPT.replace("0x421004 :", "0x421004 : AT(0x441004)"))
    image = Path("tls-rom")
    run(ref, "-o", image, *args)
    run(ref, "--check", image, *args)
    execute(image, 42)
    audit(ref, image, args)
    data = image.read_bytes()
    count, = struct.unpack_from("<H", data, 56)
    for kind in [1, 7]:
        [pos] = [p for p in range(64, 64+56*count, 56)
                 if struct.unpack_from("<I", data, p)[0] == kind
                 and struct.unpack_from("<Q", data, p+16)[0] == 0x421004]
        require(struct.unpack_from("<Q", data, pos+24)[0] == 0x441004, (image, kind))
        wrong = bytearray(without_sections(data))
        wrong[pos+24] ^= 8
        Path("bad-load").write_bytes(wrong)
        run(ref, "--audit-stripped", "bad-load", *args, failure="uncaught exception")

    # Ordinary generated data, symbols and assertions see runtime header
    # sizing and the final TLS extents in the same evaluation.
    with_data = SCRIPT.replace("KEEP(*(.data*))",
                               "KEEP(*(.data*)) LONG(SIZEOF_HEADERS) LONG(extent) QUAD(ADDR(.tdata))")
    with_data = with_data.replace(" .bss :", " extent = SIZEOF(.tbss) + SIZEOF(.tdata);\n  .bss :")
    with_data = with_data.replace("*(.bss*)", 'ASSERT(extent == 12, "TLS size"); *(.bss*)')
    script.write_text(with_data)
    image = Path("tls-data")
    run(ref, "-o", image, *args)
    run(ref, "--check", image, *args)
    execute(image, 42)
    check_block(image, expected, 0x421004)
    audit(ref, image, args)
    data = image.read_bytes()
    require(symbols(image)["extent"][0] == 12, "incorrect assigned TLS extent")
    require(struct.unpack_from("<IQ", data, at(data, 0x420008)) == (12, 0x421004),
            "incorrect forward TLS reference")
    require(struct.unpack_from("<I", data, at(data, 0x420004))[0] ==
            64+56*struct.unpack_from("<H", data, 56)[0], "stale generated header size")

    # Mixing TLS attributes, ordinary data in the template, NOBITS
    # before initialized TLS and holes in the file image are invalid.
    body = ".tdata 0x421004 : { *(SORT_BY_NAME(.tdata.*)) }"
    for invalid in [
        SCRIPT.replace(body, "").replace("KEEP(*(.data*))", "KEEP(*(.data*)) *(.tdata.*)"),
        SCRIPT.replace(".data : { KEEP(*(.data*)) }", "").replace(body, body+" .data : { KEEP(*(.data*)) }"),
        SCRIPT.replace(".tbss : { *(.tbss*) }", "").replace(body, ".tbss : { *(.tbss*) } "+body.replace("0x421004", "0x424004")),
        SCRIPT.replace(body, ".a : { *(.tdata.x) } .b 0x426000 : { *(.tdata.z) }"),
    ]:
        script.write_text(invalid)
        run(ref, "-o", "bad-tls", *args, failure="TLS template")
        require(not Path("bad-tls").exists(), "published invalid scripted TLS")

    # A pure zero-fill block aligned beyond the image base does not
    # require any proportional file extent.
    script.write_text("SECTIONS { .text 0x410000 : { *(.text) } .tbss 0x800000 : { *(.tbss) } }")
    sparse = Path("sparse-script")
    run(ref, "-o", sparse, "-T", script, "sparse.o")
    run(ref, "--check", sparse, "-T", script, "sparse.o")
    audit(ref, sparse, ["-T", script, "sparse.o"])
    execute(sparse, 0)
    inspect(sparse.read_bytes(), {"x": (0, 2**23)}, reference=False)
    require(sparse.stat().st_size < 32768, "scripted zero tail consumed file space")
