"""Recover a repeated local definition after its weak alias loses."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_positions
from link_reference_tools import assemble, at, execute, require, run


def duplicate(label, value):
    return assemble("local-"+label, f"""
        .section .text.dummy,"ax",@progbits
        .balign 16
        .type dummy,@function
        dummy: mov ${value},%eax; ret
        .size dummy,.-dummy
        .weak {label}
        .set {label},dummy
        .section .data.word,"aw",@progbits
        .type word,@object
        word: .long {value}
        .size word,.-word
        .weak {label}_word
        .set {label}_word,word
    """)


def check_local_rows(ref, producers):
    start = assemble("local-use", """
        .globl _start,override,extra,override_word,extra_word
        _start:
            call answer
            add answer_word(%rip),%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
        override:
        extra: ret
        .data
        override_word:
        extra_word: .long 0
    """)
    lost = duplicate("override", 17)
    winner = duplicate("answer", 21)
    for rev, objects in enumerate(([lost, winner], [winner, lost])):
        args = [start, *objects]
        for _, path in images(ref, producers, f"local-rows-{rev}", args, 42):
            data = path.read_bytes()
            for label in ("dummy", "word"):
                rows = symbol_positions(data, label)
                require(len(rows) == 2, (path, label, rows))
                positions = [(p, at(data, struct.unpack_from("<Q", data, p+8)[0])) for p in rows]
                [(row, pos)] = [(p, q) for p, q in positions if data[q + (label == "dummy")] == 17]
                bad = bytearray(data)
                bad[pos] ^= 1
                Path("bad-local-byte").write_bytes(bad)
                run(ref, "--audit", "bad-local-byte", *args, failure="observed bytes")
                other = "word" if label == "dummy" else "dummy"
                section = symbol_positions(data, other)[0] + 6
                for field in ("section", "size"):
                    bad = bytearray(data)
                    if field == "section":
                        bad[row+6:row+8] = data[section:section+2]
                    else:
                        bad[row+16] ^= 1
                    Path("bad-local-row").write_bytes(bad)
                    run(ref, "--audit", "bad-local-row", *args, failure="no unambiguous section label")

    # Two remaining rows cannot be distinguished by the order of the
    # symbol table. Collecting the unused copies leaves one reachable pair.
    extra = duplicate("extra", 31)
    args = [start, lost, winner, extra]
    run(ref, "-o", "ambiguous", *args)
    run(ref, "--check", "ambiguous", *args)
    execute(Path("ambiguous"), 42)
    run(ref, "--audit", "ambiguous", *args, failure="no unambiguous section label")
    args = ["--gc-sections", *args]
    for _, path in images(ref, producers, "local-rows-collected", args, 42):
        stripped(ref, path, args)
    print("Repeated local functions and objects, lost aliases and ambiguous row rejection passed")
