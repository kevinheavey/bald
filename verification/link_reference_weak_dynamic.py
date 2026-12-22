"""Weak startup probes for a dynamic table in a fixed executable."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position, symbol_positions
from link_reference_tools import assemble, at, require, run


def absent(ref, path, args):
    data = path.read_bytes()
    slot, = struct.unpack_from("<Q", data, symbol_position(data, "probe")+8)
    off = at(data, slot)
    require(struct.unpack_from("<Qi", data, off) == (7, -slot-8), path)
    for field in (0, 8):
        changed = bytearray(data)
        changed[off+field] ^= 1
        Path("wrong-probe").write_bytes(changed)
        run(ref, "--audit", "wrong-probe", *args, failure="observed bytes")
        stripped(ref, "wrong-probe", args, failure="observed bytes")

    # Bald in LLD mode localizes the hidden undefined symbol.
    for pos in symbol_positions(data, "_DYNAMIC"):
        require(data[pos+4:pos+6] in (b"\x20\0", b"\0\2") and not any(data[pos+6:pos+24]), path)
        mutations = [(4, 16), (8, 1), (16, 1)]
        if data[pos+4] == 32:
            mutations.append((6, 1))
        for field, value in mutations:
            changed = bytearray(data)
            changed[pos+field] = value
            Path("wrong-dynamic").write_bytes(changed)
            run(ref, "--audit", "wrong-dynamic", *args, failure="unexpected definition")


def check_weak_dynamic(ref, producers):
    provider = assemble("dynamic-definition", """
        .global _DYNAMIC
        _DYNAMIC = 5
    """)
    run("ar", "rcs", "dynamic.a", provider)
    for mode in ("default", "hidden"):
        visibility = ".hidden _DYNAMIC" if mode == "hidden" else ""
        start = assemble("dynamic-probe-"+mode, f"""
            .weak _DYNAMIC
            {visibility}
            .global _start,probe
            _start:
                lea _DYNAMIC(%rip), %rdi
                add probe(%rip), %edi
                add $35, %edi
                mov $60, %eax
                syscall
            .data
            probe: .quad _DYNAMIC+7
                   .long _DYNAMIC-.
        """)
        args = ["--gc-sections", start, "dynamic.a"]
        before = images(ref, producers, "probe-"+mode, args, 42)
        for _, path in before:
            stripped(ref, path, args)
            absent(ref, path, args)
        require(not symbol_positions(before[0][1].read_bytes(), "_DYNAMIC"), mode)
        supplied = [start, provider]
        after = images(ref, producers, "defined-"+mode, supplied, 52)
        for _, path in after:
            stripped(ref, path, supplied)
        for old, fresh, inputs in [(before, after, supplied), (after, before, args)]:
            out = Path("change-"+fresh[0][1].name)
            run(ref, "--repair", old[0][1], "-o", out, *inputs)
            require(out.read_bytes() == fresh[0][1].read_bytes(), out)

    strong = assemble("dynamic-required", """
        .section .data.extra,"aw",@progbits
        .quad _DYNAMIC
    """)
    for args in ([start, "-u", "_DYNAMIC"], ["--gc-sections", start, strong]):
        run(ref, "-o", "bad-dynamic", *args, failure="unresolved symbol")
        require(not Path("bad-dynamic").exists(), args)

    # A static PIE has PT_DYNAMIC. Zero would point at the wrong table.
    pie = assemble("dynamic-pie", """
        .weak _DYNAMIC
        .globl _start
        _start: ret
        .data
        .quad _DYNAMIC
    """)
    run(ref, "-o", "bad-dynamic", "-static-pie", pie, failure="unresolved symbol")
    require(not Path("bad-dynamic").exists(), pie)
    print("Absent weak _DYNAMIC, explicit definitions, static PIE rejection and repairs passed")
