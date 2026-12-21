"""The file owning a COMMON name can differ from the source of its alignment."""

from pathlib import Path
import struct

from link_reference_tools import assemble, execute, require, run, symbol_table_header, symbols


def check_common_rules(ref, linkers):
    entry = assemble("claim-entry", """
        .text
        .globl _start
        _start: mov center(%rip),%edi
            addl normal(%rip),%edi
            add $42,%edi
            mov $60,%eax
            syscall
        .bss
        .globl normal
        normal: .zero 4
    """)
    a = assemble("claim-a", ".comm center,4,64\n.comm one,4,4")
    b = assemble("claim-b", ".comm center,32,8")
    c = assemble("claim-c", ".comm center,32,16")
    dead = assemble("claim-dead", ".comm unused,8,4")
    script = Path("claim.ld")
    source = """SECTIONS {
        .text 0x401000 : { *(.text) }
        .native 0x403000 : { *(.bss*) }
        .other 0x404000 : { KEEP(*claim-a.o(COMMON)) }
        .middle 0x405000 : { *claim-b.o(COMMON) }
        .last 0x406000 : { *(COMMON) }
    }"""
    count = 0

    def compare(inputs, placement, src=source):
        nonlocal count
        script.write_text(src)
        args = ["--gc-sections", "-T", script, entry, *inputs, dead]
        for i, tool in enumerate([[ref], *linkers]):
            out = Path(f"claim-{count}-{i}")
            run(*tool, "-o", out, *args)
            table = symbols(out)
            execute(out, 42)
            for name, value in dict(center=placement, normal=0x403000, one=0x404000).items():
                require(table[name][0] == value, (tool, name, table))
            require("unused" not in table, table)
            if i == 0:
                run(ref, "--check", out, *args)
            run(ref, "--audit", out, *args)
            raw = bytearray(out.read_bytes())
            _, rows = symbol_table_header(raw)
            [record] = [p for p in rows if struct.unpack_from("<Q", raw, p+16)[0] == placement
                        and struct.unpack_from("<Q", raw, p+32)[0]]
            kind = struct.unpack_from("<I", raw, record+4)[0]
            size, _, _, align = struct.unpack_from("<QIIQ", raw, record+32)
            require((kind, size, align) == (8, 32, 64), (tool, kind, size, align))
            raw[40:48] = bytes(8)
            raw[58:64] = bytes(6)
            Path("claim-bare").write_bytes(raw)
            run(ref, "--audit-stripped", "claim-bare", *args)
        count += len(linkers)
        return args

    args = compare([a, b, c], 0x405000)
    script.write_text(source.replace("claim-b.o", "claim-c.o"))
    run(ref, "--audit-stripped", "claim-bare", *args, failure="uncaught exception")
    # Equal sizes retain the earlier owner. Swapping just b and c moves
    # the merged storage, while a still supplies the largest alignment.
    compare([a, c, b], 0x406000)
    compare([b, a, c], 0x405000, source.replace("*claim-b.o(COMMON)",
        "*(EXCLUDE_FILE(*claim-c.o *dead.o) COMMON)"))
    # The same rules work for a declaration inside a mandatory archive.
    run("ar", "rcs", "claims.a", b)
    compare([a, "--whole-archive", "claims.a", "--no-whole-archive", c], 0x405000,
            source.replace("*claim-b.o", "claims.a:claim-b.o"))
    # Without an explicit COMMON matcher the allocation follows body
    # assignments in the existing BSS. Its own alignment still applies.
    script.write_text("""SECTIONS {
        .text 0x401000 : { *(.text) }
        .bss 0x403000 : { *(.bss) high = .; }
    }""")
    slot = assemble("claim-single", ".comm center,32,64")
    args = ["--gc-sections", "-T", script, entry, slot]
    for i, tool in enumerate([[ref], *linkers]):
        out = Path(f"claim-orphan-{i}")
        run(*tool, "-o", out, *args)
        execute(out, 42)
        table = symbols(out)
        require([table[k][0] for k in ["normal", "high", "center"]] ==
                [0x403000, 0x403004, 0x403040], (tool, table))
        raw = out.read_bytes()
        _, rows = symbol_table_header(raw)
        storage = [p for p in rows if struct.unpack_from("<I", raw, p+4)[0] == 8
                   and struct.unpack_from("<Q", raw, p+32)[0]]
        require(len(storage) == 1 and struct.unpack_from("<Q", raw, storage[0]+32)[0] == 96,
                (tool, storage))
        run(ref, "--audit", out, *args)
    return count + len(linkers)
