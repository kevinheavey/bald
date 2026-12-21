"""Explicit PT_LOAD boundaries, inherited names and sectionless audits."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, at, execute, require, run, symbols


SOURCE = """
PHDRS {
  table PT_PHDR PHDRS FLAGS(4);
  code PT_LOAD FILEHDR PHDRS FLAGS(5);
  cold PT_LOAD FLAGS(5);
  heap PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .text 0x401000 : { *(.text) } :code
  .cold 0x402000 : { *(.text.cold) } :cold
  .data 0x403000 : { *(.data*) } :heap
  .bss : { *(.bss*) }
  table_size = SIZEOF_HEADERS;
}
"""


def without_sections(data):
    bare = bytearray(data)
    bare[40:48] = bytes(8)
    bare[58:64] = bytes(6)
    path = Path("no-sections")
    path.write_bytes(bare)
    return path


def check_phdr(ref, linkers, loads):
    obj = assemble("segments", """
        .globl _start
        _start:
            call cold_fn
            add value(%rip),%edi
            add spare(%rip),%edi
            mov $60,%eax
            syscall
        .section .text.cold,"ax"
        .globl cold_fn
        cold_fn: mov $2,%edi
            ret
        .section .data.input,"aw"
        .globl value
        value: .long 40
        .section .bss.input,"aw",@nobits
        .globl spare
        spare: .zero 32
    """)
    script = Path("segments.ld")
    inputs = ["-T", script, obj]
    external = 0
    family = [*linkers]
    if lld := shutil.which("ld.lld"):
        family.append([lld, "--build-id=none", "-e", "_start", "-static"])
    combined = SOURCE.replace("  cold PT_LOAD FLAGS(5);", "").replace(" :cold", "")
    short = SOURCE.replace("  table PT_PHDR PHDRS FLAGS(4);", "").replace(" FILEHDR PHDRS", "")
    short = short.replace("  stack PT_GNU_STACK FLAGS(6);", "")
    # Keeping the shared tag while moving the second output across unused
    # pages requires a linear file extent with a gap. An explicit split
    # instead leaves the gap unmapped and takes space only for live pages.
    wide = combined.replace("0x402000", "0x410000").replace("0x403000", "0x411000")
    split = SOURCE.replace("0x402000", "0x410000").replace("0x403000", "0x411000")
    banks = """
    MEMORY {
      ROM (rx) : ORIGIN = 0x401000, LENGTH = 8K
      RAM (rw) : ORIGIN = 0x403000, LENGTH = 4K
    }
    """ + SOURCE.replace(".text 0x401000", ".text").replace(".data 0x403000", ".data")
    banks = banks.replace("} :code", "} >ROM :code").replace("} :cold", "} >ROM :cold")
    banks = banks.replace("} :heap", "} >RAM :heap").replace("*(.bss*) }", "*(.bss*) } >RAM")
    for n, (source, flags, kinds) in enumerate([
        (SOURCE, [5, 5, 6], [6, 1, 1, 1, 0x6474e551]),
        (combined, [5, 6], [6, 1, 1, 0x6474e551]),
        (short, [5, 5, 6], [1, 1, 1]),
        (wide, [5, 6], [6, 1, 1, 0x6474e551]),
        (split, [5, 5, 6], [6, 1, 1, 1, 0x6474e551]),
        (banks, [5, 5, 6], [6, 1, 1, 1, 0x6474e551]),
        (SOURCE.replace("0x402000", "0x401080"), [5, 5, 6], [6, 1, 1, 1, 0x6474e551]),
        (SOURCE.replace("0x401000", "0x400000 + SIZEOF_HEADERS"), [5, 5, 6], [6, 1, 1, 1, 0x6474e551]),
    ]):
        script.write_text(source)
        for i, linker in enumerate([[ref], *family]):
            path = Path(f"declared-{n}-{i}")
            run(*linker, "-o", path, *inputs)
            execute(path, 42)
            data = path.read_bytes()
            actual = list(loads(data))
            require([p[0] for p in actual] == flags, (linker, n, actual))
            require([struct.unpack_from("<I", data, 64+56*k)[0] for k in range(len(kinds))] == kinds,
                    (linker, n, "program order"))
            require(symbols(path)["table_size"][0] == 64 + 56 * len(kinds), "SIZEOF_HEADERS")
            base = 0x411000 if n in (3, 4) else 0x403000
            require(actual[-1][2:] == (base, 4, 36), (linker, n, "inherited BSS", actual))
            if n == 3:
                require(actual[0][3] > 0x10000 and data[0x3000:0xf000] == bytes(0xc000),
                        (linker, "linear file gap"))
            if n == 4:
                require(len(data) < 0x8000, (linker, "unmapped gap costs file space"))
            if n == 6:
                require(struct.unpack_from("<QQ", data, actual[1][1]+8) == (0x1080, 0x401080),
                        (linker, n, actual))
            if n == 7:
                entry, = struct.unpack_from("<Q", data, 24)
                require(entry == 0x400000+64+56*len(kinds), (linker, "unexpected front padding"))
            if n != 2:
                require(actual[0][2] == 0x400000, (linker, n, "header coverage"))
            if i == 0:
                run(ref, "--check", path, *inputs)
            else:
                external += 1
            run(ref, "--audit", path, *inputs)
            # Omit the entire section directory. Recover all extents from the script.
            run(ref, "--audit-stripped", without_sections(data), *inputs)

    script.write_text(SOURCE.replace("0x401000", "0x400000 + SIZEOF_HEADERS - 1"))
    run(ref, "-o", "overlap-headers", *inputs, failure="invalid declared load map")
    require(not Path("overlap-headers").exists(), "published overlapping ELF headers")
    script.write_text(SOURCE)
    good = Path("declared-0-0").read_bytes()
    changes = [
        (56, "H", 4, "PHDRS count"),
        (64+4, "I", 5, "header mismatch"),
        (64+24, "Q", 0x400048, "header mismatch"),
        (64+32, "Q", 56*4, "header mismatch"),
        (64+56+24, "Q", 0x401000, "header mismatch"),
        (64+2*56+40, "Q", 16, "header mismatch"),
        (64+4*56+48, "Q", 128, "header mismatch"),
    ]
    for pos, fmt, value, reason in changes:
        changed = bytearray(good)
        struct.pack_into("<"+fmt, changed, pos, value)
        require(changed != good, ("inactive mutation", pos))
        Path("bad-segment").write_bytes(changed)
        run(ref, "--check", "bad-segment", *inputs, failure="declared layout")
        for option in ["--audit", "--audit-stripped"]:
            run(ref, option, "bad-segment", *inputs, failure=reason)
    for before, after, reason in [
        (":cold", ":missing", "segment name"),
        (":cold", ":code :cold", "segment name"),
        ("heap PT_LOAD FLAGS(6)", "heap PT_LOAD FLAGS(7)", "unsupported PHDRS"),
        ("FLAGS(5)", "FLAGS(4294967301)", "unsupported PHDRS"),
        ("heap PT_LOAD FLAGS(6)", "heap PT_LOAD FLAGS(4)", "PHDRS assignment"),
        (":heap", ":code", "PHDRS assignment"),
        ("cold PT_LOAD", "code PT_LOAD", "unsupported PHDRS"),
        ("0x403000", "0x402080", "invalid executable placement"),
    ]:
        script.write_text(SOURCE.replace(before, after))
        run(ref, "-o", "bad-plan", *inputs, failure=reason)
        require(not Path("bad-plan").exists(), (before, after))
    check_header_words(ref)
    external += check_bss_load(ref, family, loads)
    external += check_physical(ref, family, script, obj)
    return external + check_remap(ref, family, script, obj), len(changes) + 4


def check_remap(ref, family, script, obj):
    # Changing just the second file page would remap the first function.
    # Duplicate the exact bytes to defeat checks of the pieces in isolation.
    script.write_text(SOURCE.replace("0x402000", "0x401080"))
    args = ["-T", script, obj]
    raw = bytearray(Path("declared-6-0").read_bytes())
    pos = 64 + 2*56 + 8
    off = struct.unpack_from("<Q", raw, pos)[0]
    new = (len(raw) + 4095) // 4096 * 4096 + off % 4096
    raw.extend(bytes(new - len(raw)))
    raw.extend(raw[off:off+6])
    struct.pack_into("<Q", raw, pos, new)
    run(ref, "--audit-stripped", without_sections(raw), *args, failure="load map")

    # A BSS-only load can replace all preceding data on the same page
    # with anonymous zeroes. It must start on a different page.
    split = SOURCE.replace("stack PT_GNU_STACK", "blank PT_LOAD FLAGS(6); stack PT_GNU_STACK")
    split = split.replace("*(.bss*) }", "*(.bss*) } :blank")
    script.write_text(split)
    run(ref, "-o", "remap-bad", *args, failure="declared load map")
    for i, linker in enumerate(family):
        out = Path(f"remap-{i}")
        run(*linker, "-o", out, *args)
        run(ref, "--audit", out, *args, failure="uncaught exception")
        run(ref, "--audit-stripped", without_sections(out.read_bytes()), *args, failure="load map")
    return len(family)


def check_physical(ref, family, script, obj):
    """A PT_LOAD AT clause sets p_paddr independently of virtual placement."""
    base = SOURCE.replace("heap PT_LOAD", "heap PT_LOAD AT(0x812000)")
    inputs = ["-T", script, obj]
    script.write_text(base)
    # GNU BFD can expand a segment to cover the VMA/LMA difference
    # for a segment-only AT clause. LLD uses the linear extent here.
    linear = [link for link in family if "ld.bfd" not in link]
    field = 64 + 3*56 + 24
    for i, tool in enumerate([[ref], *linear]):
        out = Path(f"physical-{i}")
        run(*tool, "-o", out, *inputs)
        execute(out, 42)
        raw = out.read_bytes()
        require(struct.unpack_from("<QQ", raw, field-8) == (0x403000, 0x812000), tool)
        require(symbols(out)["value"][0] == 0x403000, tool)
        if i == 0:
            run(ref, "--check", out, *inputs)
        run(ref, "--audit", out, *inputs)
        run(ref, "--audit-stripped", without_sections(raw), *inputs)
    wrong = bytearray(Path("physical-0").read_bytes())
    struct.pack_into("<Q", wrong, field, 0x403000)
    Path("physical-bad").write_bytes(wrong)
    run(ref, "--check", "physical-bad", *inputs, failure="declared layout")
    run(ref, "--audit", "physical-bad", *inputs, failure="header mismatch")
    run(ref, "--audit-stripped", without_sections(wrong), *inputs, failure="header mismatch")
    for invalid in ["0xfffffffffffffff0", "18446744073709551616"]:
        script.write_text(base.replace("0x812000", invalid))
        run(ref, "-o", "physical-fails", *inputs, failure="uncaught exception")
    script.write_text(SOURCE.replace("PT_PHDR PHDRS", "PT_PHDR PHDRS AT(16)"))
    run(ref, "-o", "physical-fails", *inputs, failure="unsupported PHDRS")
    return len(linear)


def check_bss_load(ref, family, loads):
    """An empty initialized section can still affect a BSS-only load."""
    obj = assemble("heap-only", """
        .globl _start
        _start:
            movzbl last_byte(%rip),%edi
            movb $42,last_byte(%rip)
            movzbl last_byte(%rip),%eax
            add %eax,%edi
            mov $60,%eax
            syscall
        .data
        .section .bss.items,"aw",@nobits
        .skip 8191
        last_byte: .skip 1
    """)
    script = Path("heap-only.ld")
    args = ["-T", script, obj]
    source = """
        PHDRS {
          code PT_LOAD FILEHDR PHDRS FLAGS(5);
          heap PT_LOAD FLAGS(6);
        }
        SECTIONS {
          .text 0x401000 : { *(.text) } :code
          . = ALIGN(4096);
          .data : { *(.data) } :heap
          .items : { *(.bss.items) } :heap
        }
    """
    for explicit in (True, False):
        script.write_text(source if explicit else source.replace(".data : { *(.data) } :heap", ""))
        for i, linker in enumerate([[ref], *family]):
            path = Path(f"heap-only-{explicit}-{i}")
            run(*linker, "-o", path, *args)
            execute(path, 42)
            data = path.read_bytes()
            text, heap = loads(data)
            perm, pos, base, size, mem = heap
            require((text[0], perm, base, mem) == (5, 6, 0x402000, 8192), (linker, text, heap))
            # LLD and Bald can place an empty orphan .data after .items.
            # Then p_filesz spans 8192 zero bytes in the file and the
            # loader no longer supplies zero-fill.
            if size:
                require(not explicit and i != 0 and size == mem, (linker, "unexpected file extent", heap))
                offset = struct.unpack_from("<Q", data, pos+8)[0]
                require(data[offset:offset+size] == bytes(size), (linker, "heap contents"))
            run(ref, "--audit", path, *args, failure="unmapped zero-fill" if size else None)
            run(ref, "--audit-stripped", without_sections(data), *args,
                failure="observed bytes or load map" if size else None)
    return 2*len(family)


def many_outputs(ref, loads, count, obj):
    # Interleave two runs of exact selectors. Only the initialized data
    # has an explicit heap tag. Even the last NOBITS row must inherit it.
    order = [*range(0, count, 2), *range(1, count, 2)]
    script = Path("many.ld")
    script.write_text("""
        PHDRS {
          code PT_LOAD FILEHDR PHDRS FLAGS(5);
          heap PT_LOAD FLAGS(6);
          stack PT_GNU_STACK FLAGS(6);
        }
        SECTIONS {
          .text 0x401000 : { *(.text) } :code
          .data 0x402000 : { *(.data) } :heap
    """ + "".join(f".slot{i} : {{ *(.bss.s{i}) }}\n" for i in order) + """
          .claimed : { *(.bss.s0) }
          ASSERT(SIZEOF_HEADERS == 232, "unexpected header count")
        }
    """)
    path = Path("many-outputs")
    run(ref, "-o", path, "-T", script, obj)
    execute(path, 0)
    data = path.read_bytes()
    ph = list(loads(data))
    require([p[0] for p in ph] == [5, 6], "scripted load permissions")
    require(ph[-1][2:] == (0x402000, 4, 4+count), "scripted zero-fill extent")
    shoff = struct.unpack_from("<Q", data, 40)[0]
    size, strings = struct.unpack_from("<HH", data, 60)
    require(size == count+6, "missing or repeated scripted output")
    names = struct.unpack_from("<Q", data, shoff+64*strings+24)[0]
    for pos, index in enumerate(order):
        name, kind, flags, addr, _, length = struct.unpack_from("<II4Q", data, shoff+64*(pos+3))
        start = names+name
        require(data[start:data.index(0, start)] == f".slot{index}".encode(), ("script order", pos))
        require((kind, flags, addr, length) == (8, 3, 0x402004+pos, 1), ("script row", index))

def check_header_words(ref):
    # __start_meta takes the section-boundary fallback path. The alias,
    # both emitted words and the relocation must see the declared map.
    obj = assemble("front", """
        .globl _start
        _start:
          lea __ehdr_start(%rip),%rsi
          mov $7,%edi
          cmp %rsi, payload(%rip)
          jne finish
          cmp %rsi, payload+8(%rip)
          jne finish
          cmp $0x400000,%rsi
          jne finish
          lea __start_meta(%rip),%rdi
          mov (%rdi),%edi
        finish:
          mov $60,%eax
          syscall
        .section meta,"a",@progbits
          .long 42
        .section .note.GNU-stack,"",@progbits
    """)
    script = Path("front.ld")
    script.write_text("""
    PHDRS {
      boot PT_LOAD FILEHDR PHDRS FLAGS(5);
      ro PT_LOAD FLAGS(4);
      ram PT_LOAD FLAGS(6);
    }
    SECTIONS {
      .text 0x400000 + SIZEOF_HEADERS : { *(.text) } :boot
      head = __ehdr_start;
      meta 0x401000 : { *(meta) } :ro
      .payload 0x402000 : { payload = .; QUAD(head) QUAD(__ehdr_start) } :ram
    }
    """)
    args = ["-e", "_start", "-T", script, obj]
    path = Path("front")
    run(ref, "-o", path, *args)
    execute(path, 42)
    data = path.read_bytes()
    table = symbols(path)
    require(table["head"][0] == table["__ehdr_start"][0] == 0x400000, "stale header alias")
    pos = at(data, 0x402000)
    require(struct.unpack_from("<QQ", data, pos) == (0x400000, 0x400000), "stale header words")
    run(ref, "--check", path, *args)
    run(ref, "--audit", path, *args)
    run(ref, "--audit-stripped", without_sections(data), *args)
    for off in (pos, pos+8):
        bad = bytearray(data)
        struct.pack_into("<Q", bad, off, 0x3ff000)
        prior = without_sections(bad)
        run(ref, "--audit-stripped", prior, *args, failure="observed bytes")
        fixed = Path(f"front-repaired-{off}")
        run(ref, "--repair", prior, "-o", fixed, *args)
        require(fixed.read_bytes() == data, "stale word survived repair")
