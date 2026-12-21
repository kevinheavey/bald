"""SECTIONS definitions across archive search, placement, relocation and ELF readback."""

from pathlib import Path
import struct

from link_reference import named_sections
from link_reference_tools import assemble, at, execute, require, run, symbol_table, symbols


def symbol_offset(data, name):
    start, size, names = symbol_table(data)
    rows = []
    for pos in range(start, start+size, 24):
        off = names + struct.unpack_from("<I", data, pos)[0]
        if data[off:data.index(0, off)] == name.encode():
            rows.append(pos)
    [pos] = rows
    return pos


def check_symbols(ref, linkers, gnu):
    start = assemble("labels", """
        .globl _start
        _start:
            mov begin(%rip), %edi
            add $span, %edi
            add $count, %edi
            mov $60, %eax
            syscall
        .section .data.values,"aw"
        .long 21,22,23,24
        .section .data.ptr,"aw"
        .globl refs
        refs:
            .quad begin, limit, snapshot, span, count, address, image_end
    """)
    # A definition supplied by the script must precede the first lazy
    # search, even when a required file follows that archive.
    alt = assemble("override", """
        .data
        .globl begin, should_stay_lazy
        begin: .long 123
        should_stay_lazy: .long 42
    """)
    tail = assemble("labels_tail", '.section .data.extra,"aw"\n.globl extra\nextra: .long 1')
    run("ar", "rcs", "override.a", alt)
    script = Path("labels.ld")
    source = """
    SECTIONS {
      . = 0x430000;
      .text : { *(.text*) }
      . = ALIGN(0x1000);
      .payload : {
          begin = .;
          KEEP(*(.data.values))
          limit = .;
          snapshot = ABSOLUTE(.);
          . = ALIGN(64);
          ASSERT(. == begin + 64, "alignment");
          KEEP(*(.data.ptr))
          *(.data*)
      }
      span = limit - begin;
      count = span / 4;
      address = ADDR(.payload);
      image_end = .;
    }
    """
    script.write_text(source)
    args = ["--gc-sections", "-T", script, start, tail]
    lazy = [*args[:-1], "override.a", tail]
    base = 0x431000
    values = dict(begin=base, limit=base+16, snapshot=base+16, span=16, count=4,
                  address=base, image_end=base+64+56)
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"script-symbols-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 41)
        rows = symbols(image)
        data = image.read_bytes()
        [section] = named_sections(data, ".payload")
        index = (section-struct.unpack_from("<Q", data, 40)[0])//64
        for name, value in values.items():
            require(rows[name][0] == value, (linker, name, rows[name]))
            expected = 0xfff1 if name in {"snapshot", "span", "count"} else index
            require(struct.unpack_from("<H", data, symbol_offset(data, name)+6)[0] == expected,
                    (linker, name, "wrong section"))
        require(struct.unpack_from("<7Q", data, at(data, base+64)) == tuple(values.values()),
                (linker, "relocations"))
        run(ref, "--audit", image, *args)
        run("strip", "-o", "labels.stripped", image)
        run(ref, "--audit-stripped", "labels.stripped", *args)

    image = Path("script-symbols-0")
    run(ref, "--check", image, *args)
    data = image.read_bytes()
    for pos, fmt, value, message in [
        (symbol_offset(data, "snapshot")+8, "Q", base, "stale absolute assignment"),
        (symbol_offset(data, "limit")+6, "H", 1, "wrong script symbol section"),
        (symbol_offset(data, "begin")+6, "H", 0xfff1, "missing script symbol section"),
        (at(data, base+64), "Q", base+4, "observed bytes"),
    ]:
        changed = bytearray(data)
        struct.pack_into("<"+fmt, changed, pos, value)
        Path("damaged-label").write_bytes(changed)
        run(ref, "--check", "damaged-label", *args, failure="image does not satisfy")
        run(ref, "--audit", "damaged-label", *args, failure=message)
        if message == "observed bytes":
            run(ref, "--audit-stripped", "damaged-label", *args, failure=message)

    # GNU scalar literals in a body are section-relative. ABSOLUTE
    # forces a section-independent value. Check replacement as well.
    script.write_text(source.replace("begin = .;", "off = 7; begin = .;")
                      .replace("count = span / 4;", "count = 1; count = count + 3;"))
    for i, linker in enumerate([[ref], *gnu]):
        out = Path(f"script-relative-{i}")
        # GNU search reserves these names before encountering a
        # conflicting archive. LLD mode extracts the member first.
        run(*linker, "-o", out, *lazy)
        require("should_stay_lazy" not in symbols(out), "script assignment lost to archive")
        require(symbols(out)["off"] == (base+7, "D"), (linker, "body scalar"))
        execute(out, 41)
        run(ref, "--audit", out, *lazy)
    for bad in [
        source.replace("span / 4", "DEFINED(unknown) ? 1 : missing"),
        source.replace("span / 4", "span / 0"),
        source.replace("begin = .;", "begin = limit;"),
        source.replace("span / 4", "count + 1"),
        source.replace("count =", "10 ="),
    ]:
        script.write_text(bad)
        run(ref, "-o", "bad-label", *args, failure="unsupported script")
        require(not Path("bad-label").exists(), "failed resolution wrote an image")
    return len(linkers) + len(gnu)


def check_globals(ref, linkers):
    entry = assemble("script-client", """
        .globl _start
        _start:
            call *dispatch(%rip)
            add $fallback,%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
        .data
        .globl dispatch
        dispatch: .quad alias, snapshot, present
    """)
    helper = assemble("script-provider", """
        .section .text.helper,"ax"
        .globl handler
        handler: mov $35, %eax
                 ret
    """)
    optional = assemble("script-optional", """
        .section .text.optional,"ax"
        .globl unrequested
        unrequested: ret
    """)
    tail = assemble("script-end", ".globl unused\nunused: ret")
    run("ar", "rcs", "script-lib.a", helper, optional)
    script = Path("globals.ld")
    source = """
    SECTIONS {
        . = DEFINED(dispatch) ? base : 0x420000;
        .code : { *(.text) *(.text.*) }
        alias = handler;
        snapshot = ABSOLUTE(handler);
        present = DEFINED(handler);
        fallback = DEFINED(unrequested) ? 99 : 7;
        . = ALIGN(4096);
        .table : {
            *(.data)
            QUAD(handler)
            LONG(DEFINED(alias))
            LONG(DEFINED(missing))
            ASSERT(dispatch == ADDR(.table), "input value");
        }
    }
    """
    script.write_text(source)
    args = ["--defsym=base=0x480000", "--gc-sections", "-T", script, entry, "script-lib.a", tail]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"globals-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        syms = symbols(image)
        require(not {"unused", "unrequested"} & syms.keys(), "conditional reference extracted a member")
        addr = syms["handler"][0]
        require(syms["_start"][0] == 0x480000 and syms["alias"] == (addr, "T") and
                syms["snapshot"] == (addr, "A") and syms["present"] == (1, "A"), (linker, syms))
        data = image.read_bytes()
        require(struct.unpack_from("<4QII", data, at(data, syms["dispatch"][0])) ==
                (addr, addr, 1, addr, 1, 0), "input, script and command-line lookup")
        run(ref, "--audit", image, *args)
        run(ref, "--audit-stripped", image, *args)
    run(ref, "--check", "globals-0", *args)
    run(ref, "--check", "globals-0", "--defsym=base=0x490000", *args[1:],
        failure="image does not satisfy")
    # A local with the requested spelling does not supply a global
    # value. Its input section is still selected through the entry.
    local = assemble("private-handler", ".globl _start\n_start: ret\nhandler: ret")
    script.write_text("SECTIONS { . = 0x440000; .text : { *(.text) } seen = DEFINED(handler); }")
    run(ref, "-o", "private", "-T", script, local, "script-lib.a")
    require(symbols("private")["seen"] == (0, "A"), "local or dormant symbol was imported")
    script.write_text(source.replace("alias = handler", "alias = absent"))
    run(ref, "-o", "missing-import", *args, failure="unresolved symbol")
    return len(linkers)
