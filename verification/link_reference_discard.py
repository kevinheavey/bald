"""First-match exclusion, marked roots and live orphan diagnostics."""

from pathlib import Path
import struct
import subprocess

from link_reference_tools import assemble, at, execute, require, run, symbols


def check_discard(ref, linkers, gnu):
    entry = assemble("omit-entry", """
        .text
        .globl _start
        _start: mov x(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.slot,"aw"
        .globl x
        x: .long 42
        .section .data.mark,"awR"
        .globl marked
        marked: .long 64
        .section .trail,"aw"
        .globl trailer
        trailer: .long 96
    """)
    extra = assemble("omit-extra", """
        .section .data.slot,"aw"
        .globl other
        other: .long 99
    """)
    script = Path("omit.ld")
    text = ".text 0x401000 : { *(.text) }"
    data = ".data 0x403000 : { KEEP(*omit-entry.o(.data.slot)) LONG(0x10203040) }"
    catch = "/DISCARD/ : { *(*) }"
    count = 0

    def compare(body, family, flags=(), names=()):
        nonlocal count
        script.write_text("SECTIONS { " + body + " }")
        args = [*flags, "-T", script, entry, extra]
        for i, linker in enumerate([[ref], *family]):
            out = Path(f"omit-{count}-{i}")
            run(*linker, "-o", out, *args)
            execute(out, 42)
            table = symbols(out)
            require(table["x"][0] == 0x403000, (args, table))
            require({n for n in ("marked", "other", "trailer") if n in table} == set(names),
                    (args, linker, table))
            if i == 0:
                run(ref, "--check", out, *args)
            run(ref, "--audit", out, *args)
            raw = bytearray(out.read_bytes())
            addr = at(raw, 0x403000)
            require(struct.unpack_from("<II", raw, addr) == (42, 0x10203040), (linker, out))
            raw[40:48] = bytes(8)
            raw[58:64] = bytes(6)
            Path("omit-bare").write_bytes(raw)
            run(ref, "--audit-stripped", "omit-bare", *args)
        count += len(family)
        return out, args

    # A final catch-all cannot claim earlier inputs or private LONG data.
    for flags in [(), ("--gc-sections",)]:
        out, args = compare(f"{text} {data} {catch}", linkers, flags)
        script.write_text(f"SECTIONS {{ {text} {catch} {data} }}")
        run(ref, "--audit", out, *args, failure="missing live target for discarded section")
        run(ref, "--audit-stripped", "omit-bare", *args, failure="missing live target for discarded section")

    # Drop just one of two equal names before a broader selector sees it.
    first = "/DISCARD/ : { *omit-extra.o(.data.slot) *(.data.mark) }"
    wide = data.replace("*omit-entry.o", "*")
    compare(f"{text} {first} {wide} {catch}", linkers)
    compare(f"{text} {data} {catch}", linkers, ("--orphan-handling=error",))
    compare(f"{text} {data}", gnu, ("--orphan-handling=discard",))
    for policy in ["warn", "place"]:
        out, args = compare(f"{text} {data}", linkers, ("--orphan-handling=" + policy,),
                            ("other", "marked", "trailer"))
        p = subprocess.run([ref, "--audit", out, *args], capture_output=True, text=True, timeout=10)
        require(p.returncode == 0, p)
        for sec in (".trail", ".data.mark", ".data.slot"):
            require(p.stderr.count("orphan section " + sec + " ") == (policy == "warn"), p.stderr)
        run(ref, "--audit", out, "--orphan-handling=error", *args[1:], failure="orphan section")
    # The unclaimed .trail is dead under GC. A marked input remains
    # live until explicitly discarded, even without a relocation to it.
    script.write_text(f"SECTIONS {{ {text} {first} {wide} }}")
    strict = ["--orphan-handling", "error", "-T", script, entry, extra]
    run(ref, "-o", "omit-fails", *strict, failure="orphan section .trail")
    run(ref, "-o", "omit-live", "--gc-sections", *strict)
    run(ref, "--audit", "omit-live", "--gc-sections", *strict)
    script.write_text(f"SECTIONS {{ {text} {data} }}")
    run(ref, "-o", "omit-fails", "--gc-sections", *strict, failure="orphan section .data.mark")
    run(ref, "-o", "omit-implicit", "--orphan-handling=discard", entry)
    implicit = symbols("omit-implicit")
    require("marked" in implicit and "trailer" not in implicit, implicit)
    execute(Path("omit-implicit"), 42)
    for invalid in ["0x405000 : { *(.data.*) }", ": { QUAD(1) }",
                    ": { dodgy = .; }", "(NOLOAD) : { *(.data.*) }"]:
        script.write_text(f"SECTIONS {{ {text} {data} /DISCARD/ {invalid} }}")
        run(ref, "-o", "omit-fails", "-T", script, entry, failure="uncaught exception")
    run(ref, "-o", "omit-fails", "--orphan-handling=bad", entry, failure="usage")
    return count
