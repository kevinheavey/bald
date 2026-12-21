"""Relocation liveness and symbol binding are distinct from archive demand."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_positions
from link_reference_tools import assemble, require, run


def check_live(ref, producers):
    start = assemble("live-entry", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    good = assemble("live-answer", """
        .section .text.answer,"axG",@progbits,answer,comdat
        .global answer
        answer: mov $42,%eax; ret
    """)
    loser = assemble("losing-site", """
        .section .text.answer,"axG",@progbits,answer,comdat
        .global answer
        answer: call unavailable; ret
    """)
    dead = assemble("dead-site", """
        .section .text.unused,"ax",@progbits
        .global dangling
        dangling: call unavailable; ret
    """)
    excluded = assemble("excluded-site", """
        .section .data.ignored,"awe",@progbits
        .global ignored
        ignored: .quad unavailable
    """)
    # Only the reference in the collected section requests this member.
    # Its retained data survives GC even if the provider's code does not.
    supplied = assemble("dead-provider", """
        .section .text.supply,"ax",@progbits
        .global unavailable
        unavailable: ret
        .section .data.pulled,"awR",@progbits
        .global pulled
        pulled: .long 77
    """)
    run("ar", "rcsT", "live-supply.a", supplied)
    run("ar", "rcs", "live-archive.a", dead)
    for case, inputs in [
        ("collected", ["--gc-sections", start, good, dead]),
        ("excluded", [start, good, excluded]),
        ("loser", [start, good, loser]),
        ("pulled", ["--gc-sections", start, good, dead, "live-supply.a"]),
        ("dormant", [start, good, "live-archive.a"]),
    ]:
        for _, path in images(ref, producers, "live-" + case, inputs, 42):
            data = path.read_bytes()
            require(bool(symbol_positions(data, "pulled")) == (case == "pulled"), path)
            for name in ("dangling", "ignored", "unavailable"):
                for row in symbol_positions(data, name):
                    require(struct.unpack_from("<H", data, row+6)[0] == 0, (path, name))
            if case != "pulled":
                stripped(ref, path, inputs)

    # /DISCARD/ removes the same relocation even without section GC.
    script = Path("dead-refs.ld")
    text = ".text 0x401000 : { *(.text) *(.text.answer) }"
    script.write_text(f"SECTIONS {{ {text} /DISCARD/ : {{ *(.text.unused) }} }}")
    inputs = ["-T", script, start, good, dead]
    for _, path in images(ref, producers, "live-discard", inputs, 42):
        require(not symbol_positions(path.read_bytes(), "dangling"), path)
        stripped(ref, path, inputs)
    script.write_text("SECTIONS { .text 0x401000 : { *(.text*) } }")
    run(ref, "-o", "invalid-binding", *inputs, failure="unresolved symbol or duplicate definition")
    require(not Path("invalid-binding").exists(), "a restored reference must resolve")

    weak = assemble("weak-site", """
        .global _start
        .weak unavailable
        _start: mov $unavailable,%edi; add $42,%edi; mov $60,%eax; syscall
    """)
    # A dormant strong declaration cannot strengthen the weak use.
    images(ref, producers, "weak-alone", ["--gc-sections", weak, "live-archive.a"], 42)
    for inputs in [
        [start, good, dead],
        [start, loser, good],
        ["--gc-sections", "-u", "dangling", start, good, dead],
        ["--gc-sections", "-u", "unavailable", start, good, dead],
        ["--gc-sections", weak, dead],
    ]:
        run(ref, "-o", "invalid-binding", *inputs, failure="unresolved symbol")
        require(not Path("invalid-binding").exists(), "unresolved live target")
    print("Live undefined references, weak uses and pre-GC archive search passed")
