"""Use real ELF file and symbol indices for cross-file SIZE queries."""

from pathlib import Path
import struct

from link_reference_tools import (
    assemble, at, execute, require, run, static_producers, symbol_table, symbols,
)


def row(table, local, length, section):
    return f"""
        .section {section}
        .globl {table}
    {table}:
        .reloc ., R_X86_64_SIZE32, {local}
        .long 0
        .reloc ., R_X86_64_SIZE32, chosen
        .long 0
        .reloc ., R_X86_64_SIZE64, chosen+2
        .quad 0
        .reloc ., R_X86_64_SIZE64, abs_zero
        .quad 0
        .reloc ., R_X86_64_SIZE64, abs_huge
        .quad 0
        .reloc ., R_X86_64_SIZE32, pack
        .long 0
        .reloc ., R_X86_64_SIZE32, missing+7
        .long 0
        .reloc ., R_X86_64_SIZE64, 0
        .quad 0
        .quad chosen, abs_zero, missing, pack
        .weak missing
        .local {local}
        .type {local},@object
        {local}: .zero {length}
        .size {local}, .-{local}
    """


def slot(path):
    data = Path(path).read_bytes()
    start, size, strings = symbol_table(data)
    for i in range(size // 24):
        name, = struct.unpack_from("<I", data, start + 24*i)
        if data.startswith(b"chosen\0", strings + name):
            return i
    raise AssertionError(f"missing chosen in {path}")


def objects():
    # The first two inputs refer to chosen at distinct absolute symbol
    # numbers. The third input defines it at yet another index.
    caller = assemble("defining-uses", """
        .file "first"
        .globl _start
        _start:
            mov weak_head(%rip),%edi
            lea use_a(%rip),%rsi
            call add_row
            lea use_b(%rip),%rsi
            call add_row
            mov $60,%eax
            syscall
        add_row:
            add 0(%rsi),%edi
            add 4(%rsi),%edi
            add 8(%rsi),%edi
            add 16(%rsi),%edi
            add 24(%rsi),%edi
            add 28(%rsi),%edi
            add 32(%rsi),%edi
            add 36(%rsi),%edi
            add 40(%rsi),%edi
            mov 48(%rsi),%rax
            add (%rax),%edi
            ret
        .data
        .weak chosen
        .weak abs_zero,abs_huge
        .globl weak_head
        weak_head:
        .type chosen,@object
        chosen: .long 61
        .size chosen,4
        .comm pack,13,8
    """ + row("use_a", "local_a", 3, ".rodata"))
    use = assemble("defining-indirect", """
        .comm pack,29,4
        .local pad
        .data
        pad: .long 535
    """ + row("use_b", "local_b", 11, ".data"))
    definition = assemble("defining-defs", """
        .data
        .globl abs_zero,abs_huge
        .type abs_zero,@object
        .type abs_huge,@object
        .set abs_zero,0
        .size abs_zero,23
        .set abs_huge,101
        .size abs_huge,0x100000011
        .local pad_c,pad_d,pad_e
        pad_c: .long 45
        pad_d: .long 256
        pad_e: .long 733
        .globl chosen
        .type chosen,@object
        chosen: .long 5
        .zero 15
        .size chosen,.-chosen
    """)
    dormant = assemble("defining-dormant", """
        .globl dormant
        .data
        dormant: .quad 0
        .comm pack,51,8
    """)
    require(len({slot(path) for path in (caller, use, definition)}) == 3,
            "the defining slot must differ from both use-site slots")
    # Only use_b is needed strongly by the caller. That member needs
    # abs_zero, which extracts the earlier member containing chosen.
    archive = "defining.a"
    run("ar", "rcs", archive, dormant, definition, use)
    return {"archive": (caller, archive), "direct": (definition, caller, use)}


def check_image(ref, path, inputs):
    run(ref, "--audit", path, *inputs)
    execute(path, 63)
    syms = symbols(path)
    require("dormant" not in syms and syms["abs_zero"] == (0, "A"), path)
    common = syms["pack"][0]
    require(common % 8 == 0, (path, common))
    rows = [syms[s][0] for s in ("use_a", "use_b")]
    image = path.read_bytes()
    # Each row has local, strong (both widths), two absolute, merged
    # COMMON, missing weak and null sizes, followed by four addresses.
    for addr, local in zip(rows, (3, 11), strict=True):
        expected = (local, 19, 21, 23, 0x100000011, 29, 7, 0, syms["chosen"][0], 0, 0, common)
        got = struct.unpack_from("<IIQQQIIQQQQQ", image, at(image, addr))
        require(got == expected, (path, got, expected))
    bare = path.with_suffix(path.suffix + ".bare")
    run("strip", "-s", "-o", bare, path)
    stripped = bytearray(bare.read_bytes())
    stripped[40:48] = bytes(8)
    stripped[58:64] = bytes(6)
    bare.write_bytes(stripped)
    run(ref, "--audit-stripped", bare, *inputs)
    execute(bare, 63)
    return image, stripped, rows, syms


def corrupt(ref, inputs, image, stripped, rows, syms):
    # Substitute the displaced weak size, the wrong local's size,
    # the smaller COMMON, the low half of a wide size and nonzero
    # values in the null and unresolved slots.
    cases = [(0, 0, 11), (1, 0, 3), (0, 4, 4), (1, 8, 6), (0, 16, 0),
             (1, 28, 0), (0, 32, 13), (1, 36, 8), (1, 40, 1)]
    # Redirect addresses to the displaced definition or confuse zero
    # with an allocated address. Both widths of SIZE must stay intact.
    addresses = [(1, 48, syms["weak_head"][0]), (0, 56, 101),
                 (1, 64, syms["pack"][0]), (0, 72, 0)]
    bad = Path("defining-damaged")
    for mode, data in [("--audit", image), ("--audit-stripped", stripped)]:
        for fmt, mutations in [("<I", cases), ("<Q", addresses)]:
            for row, offset, value in mutations:
                changed = bytearray(data)
                struct.pack_into(fmt, changed, at(data, rows[row]) + offset, value)
                bad.write_bytes(changed)
                # Without symbols a missing COMMON pointer can also
                # prevent the audit from discovering the block's base.
                failure = "observed bytes"
                if mode == "--audit-stripped" and offset == 72:
                    failure = "cannot locate every contribution"
                run(ref, mode, bad, *inputs, failure=failure)
    return 2 * (len(cases) + len(addresses))


def check_defining(ref, bald):
    producers = static_producers(bald)
    cases = objects()
    rejected = 0
    for order, inputs in cases.items():
        baseline = Path(f"defining-{order}-reference")
        run(ref, "-o", baseline, *inputs)
        run(ref, "--check", baseline, *inputs)
        check_image(ref, baseline, inputs)
        checked = {}
        for name, producer in producers.items():
            path = Path(f"defining-{order}-{name}")
            run(*producer, "-static", "--build-id=none", "-o", path, *inputs)
            checked[name] = check_image(ref, path, inputs)
        if bald:
            for flavor in ("ld.lld", "ld.bfd"):
                require(checked[f"{flavor}-1"][0] == checked[f"{flavor}-4"][0],
                        f"{flavor} {order} output changed with worker count")
        if order == "archive":
            rejected += corrupt(ref, inputs, *checked["ld.bfd-4" if bald else "gnu"])
    print(f"Physical SIZE tables passed (external links {len(cases)*len(producers)}, "
          f"corruptions {rejected})")
