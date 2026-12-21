"""INSERT changes placement while retaining original selector priority."""

from pathlib import Path
import shutil

from link_reference_tools import assemble, execute, require, run, symbols


def check_insert(ref, linkers, gnu):
    entry = assemble("insert-entry", """
        .text
        .globl _start
        _start: call hello
            mov %eax,%edi
            mov $60,%eax
            syscall
        .section .text.special,"ax"
        .globl hello
        hello: mov $42,%eax
            ret
        .section .text.other,"ax"
        .globl other
        other: ret
    """)
    prelude = assemble("insert-head", """
        .section .head,"ax"
        .globl head
        head: nop
    """)
    base = Path("insert-main.ld")
    base.write_text("""SECTIONS {
        . = 0x401000;
        .entry : { *(.head) }
        .text : { *(.text*) }
        . = ALIGN(4096);
        .data : { *(.data*) }
    }""")
    a, b = Path("insert-a.ld"), Path("insert-b.ld")
    total = 0

    def compare(args, order, family):
        nonlocal total
        for i, linker in enumerate([[ref], *family]):
            out = Path(f"insert-image-{total}-{i}")
            run(*linker, "-o", out, *args)
            execute(out, 42)
            table = symbols(out)
            expected = 0x401000
            for name in order:
                require(table[name][0] == expected, (args, linker, name, table))
                expected += dict(head=1, _start=14, hello=6, other=1)[name]
            if i == 0:
                run(ref, "--check", out, *args)
            run(ref, "--audit", out, *args)
            bare = bytearray(out.read_bytes())
            bare[40:48] = bytes(8)
            bare[58:64] = bytes(6)
            Path("insert-bare").write_bytes(bare)
            run(ref, "--audit-stripped", "insert-bare", *args)
        total += len(family)

    family = list(linkers)
    if lld := shutil.which("ld.lld"):
        family.append([lld, "-static", "--build-id=none", "-e", "_start"])
    for side in ["BEFORE", "AFTER"]:
        a.write_text(f"SECTIONS {{ .first : {{ KEEP(*(.text.special)) }} }} INSERT {side} .text;")
        b.write_text(f"SECTIONS {{ .other : {{ KEEP(*(.text.other)) }} }} INSERT {side} .text;")
        single = ["hello", "_start", "other"] if side == "BEFORE" else ["_start", "other", "hello"]
        double = ["hello", "other", "_start"] if side == "BEFORE" else single
        compare(["-T", a, "-T", base, prelude, entry], ["head", *single], family)
        compare(["-T", a, "-T", b, "-T", base, prelude, entry], ["head", *double], family)
        compare(["-T", a, entry], single, gnu)
    a.write_text(a.read_text().replace("AFTER", "BEFORE"))
    run(ref, "--audit-stripped", "insert-bare", "-T", a, entry, failure="uncaught exception")
    # Earlier file-qualified matches retain their input. In particular
    # the default .text* cannot steal it when the new block moves later.
    a.write_text("""SECTIONS {
        .x : { KEEP(insert-*.o(.text.special)) }
        .y : { KEEP(*(.text.other)) }
    } INSERT AFTER .text;""")
    compare(["-T", a, "-T", base, "--gc-sections", "-u", "head", prelude, entry],
            ["head", "_start", "hello", "other"], family)
    for bad in ["AFTER .missing", "BETWEEN .text", "BEFORE .first"]:
        a.write_text("SECTIONS { .first : { *(.text.special) } } INSERT " + bad + ";")
        run(ref, "-o", "bad-insert", "-T", a, entry, failure="uncaught exception")
        require(not Path("bad-insert").exists(), bad)
    return total
