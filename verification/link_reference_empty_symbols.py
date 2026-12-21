"""Allocated zero-length sections and size-zero COMMON requests."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, require, run, symbols


def zero_symbol(data, name, alignment):
    pos = symbol_position(data, name)
    index, value, size = struct.unpack_from("<HQQ", data, pos+6)
    require(index != 0 and value % alignment == 0 and size == 0, (index, value, size))
    return pos


def damage(ref, path, args):
    data = bytearray(path.read_bytes())
    pos = zero_symbol(data, "endpoint", 16)
    data[pos+8] ^= 1
    bad = Path("unaligned-empty")
    bad.write_bytes(data)
    run(ref, "--check", bad, *args, failure="image does not satisfy")
    run(ref, "--audit", bad, *args, failure="invalid empty section address")
    # The first instruction computes this address with a PC32 relocation.
    # Damage only the field so a stripped audit infers the wrong endpoint.
    data = bytearray(path.read_bytes())
    data[at(data, symbols(path)["_start"][0])+3] ^= 1
    bad.write_bytes(data)
    stripped(ref, bad, args, failure="observed bytes or load map")


def check_empty_symbols(ref, producers):
    start = assemble("empty-use", """
        .global _start
        _start: lea endpoint(%rip),%rax
                mov $42,%edi
                test $15,%al
                jz 1f
                xor %edi,%edi
        1:      mov $60,%eax
                syscall
    """)
    for kind in ("text", "rodata", "data", "bss", "common"):
        src = ".comm endpoint,0,16" if kind == "common" else f"""
            .section .{kind}
            .balign 16
            .global endpoint
            endpoint:
        """
        obj = assemble("empty-" + kind, src)
        args = [start, obj]
        for tool, path in images(ref, producers, "empty-" + kind, args, 42):
            stripped(ref, path, args)
            data = path.read_bytes()
            pos = zero_symbol(data, "endpoint", 16)
            if tool == ref:
                damage(ref, path, args)
                index, = struct.unpack_from("<H", data, pos+6)
                shoff, = struct.unpack_from("<Q", data, 40)
                extent, = struct.unpack_from("<Q", data, shoff+64*index+32)
                if kind != "text":
                    require(extent == 0, (kind, "phantom byte", extent))
        if kind in ("data", "common"):
            archive = "empty-" + kind + ".a"
            run("ar", "rcsT", archive, obj)
            args = ["--gc-sections", start, archive]
            for _, path in images(ref, producers, "empty-lazy-" + kind, args, 42):
                stripped(ref, path, args)
        if kind == "common":
            # The largest alignment and the largest size can be
            # contributed by different declarations.
            other = assemble("empty-four", ".comm endpoint,4,4")
            for tool, path in images(ref, producers, "empty-grown", [start, obj, other], 42):
                data = path.read_bytes()
                pos = symbol_position(data, "endpoint")
                value, size = struct.unpack_from("<QQ", data, pos+8)
                require(value % 16 == 0 and size == 4, (tool, value, size))
    routes = assemble("empty-routes", """
        .global _start
        _start: lea __start_routes(%rip),%rax
                lea __stop_routes(%rip),%rdx
                lea endpoint(%rip),%rdi
                sub %rax,%rdx
                sub %rax,%rdi
                or %rdx,%rdi
                add $42,%edi
                mov $60,%eax
                syscall
        .section routes,"a",@progbits
        .balign 16
        .global endpoint
        endpoint:
    """)
    for tool, path in images(ref, producers, "empty-routes", [routes], 42):
        stripped(ref, path, [routes])
        names = symbols(path)
        require(names["__start_routes"][0] == names["__stop_routes"][0] ==
                names["endpoint"][0], (tool, names))
        # A missing zero-length row is only admissible with a separate
        # matching input label. Neither boundary can supply its own proof.
        data = bytearray(path.read_bytes())
        data[symbol_position(data, "__stop_routes")+8] ^= 16
        bad = Path("stale-stop")
        bad.write_bytes(data)
        reason = "invalid omitted section boundary" if tool == "ld.bfd" else "stale linker-defined symbol"
        run(ref, "--audit", bad, routes, failure=reason)
    labels = assemble("empty-no-labels", """
        .global _start
        _start: lea __start_table(%rip),%rdi
                lea __stop_table(%rip),%rax
                sub %rax,%rdi
                add $42,%edi
                mov $60,%eax
                syscall
    """)
    data = assemble("empty-table", '.section table,"a",@progbits\n.balign 32')
    for _, path in images(ref, producers, "empty-table", [labels, data], 42):
        stripped(ref, path, [labels, data])
        names = symbols(path)
        require(names["__start_table"][0] % 32 == 0 and
                names["__start_table"][0] == names["__stop_table"][0], path)
    print("Static zero-size symbols, archive extraction and COMMON alignment passed")
