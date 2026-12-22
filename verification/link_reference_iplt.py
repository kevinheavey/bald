"""A freestanding static startup can walk an empty IPLT relocation range."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def header(data):
    table, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    for i in range(count):
        kind, _, off, addr, _, size = struct.unpack_from("<IIQQQQ", data, table+56*i)
        if kind == 1 and not off and size >= 64:
            return addr, (addr+size+7) & -8
    raise AssertionError("missing header load")


def check_iplt(ref, producers):
    first, last = "__rela_iplt_start", "__rela_iplt_end"
    start = assemble("iplt-main", """
        .globl _start
        _start:
            lea bounds(%rip), %rsi
            xor %edi, %edi
            mov (%rsi), %rax
            test %rax, %rax
            je done
            cmp 8(%rsi), %rax
            jne done
            mov 16(%rsi), %rcx
            cmp 24(%rsi), %rcx
            jne done
            mov $42, %edi
        done:
            mov $60, %eax
            syscall
    """)
    # The four-byte note alignment leaves the header end halfway
    # through an eight-byte word. GNU ld aligns the empty RELA range.
    note = """
        .section .note.test,"a",@note
        .balign 4
        .long 2,1,42
        .asciz "X"
        .balign 4
        .byte 1
        .balign 4
    """
    slots = """
        .data
        .global bounds
        bounds:
            .quad __rela_iplt_start, __rela_iplt_end
            .quad __init_array_start, __init_array_end
    """
    strong = assemble("iplt-direct", slots)
    weak = assemble("iplt-weak", f".weak {first},{last}\n.hidden {first},{last}\n"+slots+note)
    run("ar", "rcsT", "iplt.a", weak)
    for name, inputs in [("strong", [start, strong]), ("weak", ["--gc-sections", start, "iplt.a"])]:
        outputs = images(ref, producers, "iplt-"+name, inputs, 42)
        if shutil.which("ld.lld"):
            path = Path("lld-iplt-"+name)
            run("ld.lld", "-static", "--build-id=none", "-o", path, *inputs)
            execute(path, 42)
            run(ref, "--audit", path, *inputs)
            outputs.append(("ld.lld", path))
        for tool, path in outputs:
            stripped(ref, path, inputs)
            data = path.read_bytes()
            names = symbols(path)
            address = names[first][0]
            begin, aligned_end = header(data)
            expected = aligned_end if tool == "ld.bfd" else begin
            require(address == names[last][0] == expected, (path, names))
            off = at(data, names["bounds"][0])
            require(struct.unpack_from("<QQ", data, off) == (address, address), path)
            if tool != ref:
                continue
            for symbol in (first, last):
                pos = symbol_position(data, symbol)
                require(struct.unpack_from("<BBH", data, pos+4) == (16, 2, 0xfff1), symbol)
                wrong = bytearray(data)
                wrong[pos+5] = 0
                Path("public-iplt").write_bytes(wrong)
                run(ref, "--audit", "public-iplt", *inputs, failure="stale linker-defined symbol")
            # Equality alone is insufficient. Check both endpoints
            # against the header location even after stripping.
            for offsets in ((0,), (8,), (0, 8)):
                wrong = bytearray(data)
                for delta in offsets:
                    wrong[off+delta] ^= 8
                Path("wrong-iplt").write_bytes(wrong)
                run(ref, "--check", "wrong-iplt", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "wrong-iplt", *inputs, failure="observed bytes")
                stripped(ref, "wrong-iplt", inputs, failure="observed bytes")

    # A real archive definition wins before synthesis. Neither a
    # private marker nor a zero-valued placeholder may displace it.
    override = assemble("iplt-defined", f".globl {first},{last}\n.set {first},88\n.set {last},88")
    run("ar", "rcs", "provided.a", override)
    inputs = [start, strong, "provided.a"]
    for _, path in images(ref, producers, "iplt-defined", inputs, 42):
        names = symbols(path)
        require(names[first][0] == names[last][0] == 88, (path, names))
        stripped(ref, path, inputs)
    print("Empty IPLT bounds, callback arrays, notes and archive overrides passed")
