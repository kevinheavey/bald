"""Read script fragments in context and search objects at the script's input position."""

from pathlib import Path

from link_reference_tools import assemble, execute, require, run, symbols


def check_sources(ref, linkers, gnu):
    root = Path("source-scripts")
    root.mkdir()
    objects = Path("source-objects")
    objects.mkdir()
    entry = assemble("source-entry", """
        .globl _start
        _start: call helper
            addl amount(%rip), %eax
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)
    data = assemble("source-amount", """
        .data
        .globl amount
        amount: .long 2
    """)
    helper = assemble("source-helper", """
        .section .text.helper,"ax"
        .globl helper
        helper: mov $40,%eax
            ret
    """)
    run("ar", "rcs", objects / "libcalled.a", helper)
    Path(data).rename(objects / data)
    body = root / "layout.inc"
    body.write_text("""
        INCLUDE text.inc
        .rw 0x403000 : { *(.data) }
    """)
    (root / "text.inc").write_text("""
        /* INCLUDE missing.inc */
        .text 0x401000 : {
            *(.text)
            KEEP(*(.text.helper))
            ASSERT(ABSOLUTE(.) > 0x401000, "INCLUDE missing.inc");
        }
    """)
    layout = root / "layout.ld"
    layout.write_text("""
        OUTPUT_FORMAT("elf64-x86-64")
        OUTPUT_ARCH(i386:x86-64)
        ENTRY(_start)
        SECTIONS {
            INCLUDE layout.inc
        }
    """)
    options = ["-L", root, "-L", objects]
    out = Path("source-linked")
    count = 0

    def compare(script, files, family):
        nonlocal count
        args = [*options, "-T", script, *files]
        for i, linker in enumerate([[ref], *family]):
            image = out.with_name(f"{out}-{count}-{i}")
            run(*linker, "-o", image, *args)
            execute(image, 42)
            table = symbols(image)
            require(table["_start"][0] == 0x401000 and table["amount"][0] == 0x403000,
                    (linker, table))
            if i == 0:
                run(ref, "--check", image, *args)
            run(ref, "--audit", image, *args)
            raw = bytearray(image.read_bytes())
            raw[40:48] = bytes(8)
            raw[58:64] = bytes(6)
            Path("source-bare").write_bytes(raw)
            run(ref, "--audit-stripped", "source-bare", *args)
        count += len(family)

    compare(layout, [entry, objects / data, "-lcalled"], linkers)
    files = root / "inputs.ld"
    files.write_text("""
        SEARCH_DIR("source-objects")
        STARTUP(source-entry.o)
        INPUT(source-amount.o)
        GROUP(-lcalled)
        INCLUDE layout.ld
    """)
    compare(files, [], gnu)
    first = root / "first.ld"
    second = root / "second.ld"
    first.write_text("""
        base_address = 0x401000;
        SECTIONS { .text base_address : { *(.text*) } }
    """)
    second.write_text("""
        SECTIONS { .rw 0x403000 : { *(.data) } }
        ASSERT(ADDR(.text) == 0x401000, "split script")
    """)
    compare(first, ["-T", second, entry, objects / data, "-l:libcalled.a"], gnu)
    # Both -L and scripts must work at their command-line positions.
    # STARTUP is the exception and prepends its object before all searches.
    special = root / "special.ld"
    special.write_text("""
        GROUP(-lcalled)
        INPUT(source-amount.o)
        STARTUP(source-entry.o)
        INCLUDE layout.ld
    """)
    args = ["-Lsource-scripts", "--library-path=source-objects", "-Tspecial.ld"]
    run(ref, "-o", out, *args)
    run(ref, "--check", out, *args)
    execute(out, 42)
    old = body.read_text()
    body.write_text(old.replace("0x403000", "0x404000"))
    run(ref, "--audit", out, *args, failure="uncaught exception")
    body.write_text(old)
    # A repeated include after the first expansion is legal.
    extra = root / "again.ld"
    (root / "empty.inc").write_text("/* deliberately empty */")
    empty = root / "empty.ld"
    empty.write_text("INCLUDE empty.inc INCLUDE empty.inc INCLUDE inputs.ld")
    run(ref, "-o", "source-again", "-L", root, "-T", empty)
    run(ref, "--audit", "source-again", "-L", root, "-T", empty)

    def reject(text, message):
        special.write_text(text)
        run(ref, "-o", "source-invalid", *args, entry, objects / data, failure=message)
        require(not Path("source-invalid").exists(), text)

    extra.write_text("INCLUDE ./special.ld")
    reject("INCLUDE again.ld", "cyclic script INCLUDE")
    reject("INCLUDE missing.ld", "missing linker input")
    reject("GROUP(-lnosuch)", "cannot find -lnosuch")
    reject("INPUT(,bad)", "invalid INPUT")
    reject("STARTUP(source-entry.o) STARTUP(source-entry.o)", "duplicate STARTUP")
    reject("OUTPUT_ARCH(aarch64) INCLUDE layout.ld", "inconsistent script targets")
    reject("OUTPUT_FORMAT(elf64-littleriscv) SECTIONS {}", "disagrees with input")
    reject("TARGET(elf32-i386)", "disagrees with input")
    reject("TARGET(elf32-avr)", "unsupported script target")
    return count
