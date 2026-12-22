"""ELF64 objects and archive members with no SHT_SYMTAB."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, named_sections, require, run, symbol_table_header, symbols


def rows(data):
    start, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    return [start + i*64 for i in range(count)]


def check_anonymous(ref, producers):
    main = assemble("anonymous-start", """
        .global _start
        _start: mov $42,%edi
                mov $60,%eax
                syscall
    """)
    plain = assemble("anonymous-data", ".data; .long 17")
    data = Path(plain).read_bytes()
    require(all(struct.unpack_from("<I", data, p+4)[0] != 2 for p in rows(data)), "unexpected symtab")
    for _, path in images(ref, producers, "anonymous", [main, plain], 42):
        run("objcopy", "-O", "binary", "-j", ".data", path, "anonymous.bin")
        require(Path("anonymous.bin").read_bytes() == struct.pack("<I", 17), path)
    # A unique named output can locate a symbol-free payload. Corrupt
    # the actual bytes or the only anchor supplied by its directory.
    image = Path("static-anonymous-0").read_bytes()
    [row] = [p for p in rows(image) if struct.unpack_from("<IQ", image, p+4) == (1, 3)]
    offset, = struct.unpack_from("<Q", image, row+24)
    for field, reason in [(offset, "observed bytes"), (row+32, "no unambiguous section label"),
                          (row+24, "no unambiguous section label")]:
        damaged = bytearray(image)
        damaged[field] ^= 1
        Path("bad-anonymous").write_bytes(damaged)
        run(ref, "--audit", "bad-anonymous", main, plain, failure=reason)
        run(ref, "--check", "bad-anonymous", main, plain, failure="image does not satisfy")

    # No symbol is needed even for a contribution reachable with GC.
    start = assemble("packet-start", """
        .global _start
        _start: mov __start_packets(%rip),%edi
                lea __stop_packets(%rip),%rcx
                lea __start_packets+4(%rip),%rdx
                cmp %rcx,%rdx
                je 1f
                xor %edi,%edi
        1:      mov $60,%eax
                syscall
    """)
    payload = assemble("packets", '.section packets,"a"; .balign 4; .long 42')
    run(ref, "-o", "baseline-packet", main)
    for name, flags in [("regular", "rcs"), ("thin", "rcsT")]:
        archive = f"packets-{name}.a"
        run("ar", flags, archive, payload)
        run(ref, "-o", f"dormant-{name}", main, archive)
        require(Path(f"dormant-{name}").read_bytes() == Path("baseline-packet").read_bytes(), name)
        run(ref, "-o", "bad-packet", start, archive, failure="unresolved symbol")
        args = ["--gc-sections", start, "--whole-archive", archive]
        for _, path in images(ref, producers, f"packets-{name}", args, 42):
            table = symbols(path)
            require(table["__stop_packets"][0] - table["__start_packets"][0] == 4, path)
            stripped(ref, path, args)

    # Stripping local symbols is fine. Missing a required table,
    # malformed section zero and symbol-dependent sections are not.
    with_local = assemble("local-blob", ".data; .local local_blob; local_blob: .long 17")
    run("objcopy", "--strip-all", with_local, "stripped-blob.o")
    run(ref, "--check", "static-anonymous-0", main, "stripped-blob.o")
    for field in (24, 32, 44):
        broken = bytearray(data)
        broken[rows(data)[0] + field] = 1
        Path("invalid-object.o").write_bytes(broken)
        reason = "section headers" if field == 32 else "invalid null section"
        run(ref, "-o", "bad-packet", main, "invalid-object.o", failure=reason)
    for kind in (4, 9, 11, 17, 18):
        broken = bytearray(data)
        struct.pack_into("<I", broken, rows(data)[1]+4, kind)
        Path("invalid-object.o").write_bytes(broken)
        run(ref, "-o", "bad-packet", main, "invalid-object.o", failure="expected one symbol table")
    broken = bytearray(Path(start).read_bytes())
    symtab, _ = symbol_table_header(broken)
    struct.pack_into("<I", broken, symtab+4, 1)
    Path("no-target-table.o").write_bytes(broken)
    run(ref, "-o", "bad-packet", main, "no-target-table.o", failure="expected one symbol table")
    require(not Path("bad-packet").exists(), "broken input left an executable")
    print("Symbol-free static data, section ranges, GC and archive extraction passed")


def check_section_anchors(ref):
    # A SIZE field or isolated cycle leaves the address unknown without
    # the directory. Other sections in the same file still have labels.
    rejected = 0
    for tag, extra in [
        ("size-only", """
            .text
            .globl _start
            _start: mov $60,%eax; mov $0,%edi; syscall
            .reloc ., R_X86_64_SIZE64, .Ldata
            .quad 0
            .data
            .Ldata: .long 88
        """),
        ("loop-only", """
            .text
            .globl _start
            _start: mov $60,%eax; mov $0,%edi; syscall
            .data
            .Lleft: .quad .Lright
            .section .rodata.right,"a",@progbits
            .Lright: .quad .Lleft
        """)]:
        obj = assemble(tag, extra)
        run(ref, "-o", tag, obj)
        run(ref, "--check", tag, obj)
        run(ref, "--audit", tag, obj)
        run(ref, "--audit-stripped", tag, obj, failure="cannot locate every contribution")
        rejected += 1
        data = Path(tag).read_bytes()
        row, = named_sections(data, ".data")
        text, = named_sections(data, ".text")
        name, = struct.unpack_from("<I", data, row)
        pos, = struct.unpack_from("<Q", data, row+24)
        # An otherwise unrelated section with the same name must still
        # cause ambiguity. Also try a missing name and stale attributes.
        for off, size, value in [
            (text, 4, name), (row, 4, 0), (row+4, 4, 8), (row+8, 8, 2),
            (row+16, 8, 0), (row+24, 8, pos+1), (row+32, 8, 1), (row+48, 8, 3)
        ]:
            broken = bytearray(data)
            broken[off:off+size] = value.to_bytes(size, "little")
            Path("bad-anchor").write_bytes(broken)
            run(ref, "--audit", "bad-anchor", obj, failure="no unambiguous section label")
            rejected += 1
        broken = bytearray(data)
        broken[pos] ^= 1
        Path("bad-anchor").write_bytes(broken)
        run(ref, "--audit", "bad-anchor", obj, failure="observed bytes")
        rejected += 1
    return rejected
