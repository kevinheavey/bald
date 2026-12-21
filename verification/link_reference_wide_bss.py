"""Exercise over-aligned NOBITS groups without materializing their gaps."""

from pathlib import Path
import struct

from link_reference_phdr import without_sections
from link_reference_tools import assemble, execute, named_sections, require, run, symbols


def many_wide(ref, linkers, loads, same):
    # A separate LOAD per reservation would exceed the 64 KiB table limit.
    count = 1172
    name = "wide-equal" if same else "wide-distinct"
    text = """
        .globl _start
        _start:
            mov final(%rip),%edi
            add $42,%edi
            mov $60,%eax
            syscall
    """
    pieces = []
    for i in range(count):
        section = ".bss.arena" if same else f".bss.slot{i}"
        pieces.append(f'.section {section},"aw",@nobits,unique,{i+1}\n.balign 8192\n')
        pieces.append("final: .skip 4\n" if i == count-1 else ".skip 4\n")
    obj = assemble(name, text + "".join(pieces))
    image = Path(name)
    run(ref, "-o", image, obj)
    execute(image, 42)
    run(ref, "--check", image, obj)
    raw = image.read_bytes()
    [(_, phdr, base, disk, size)] = [load for load in loads(raw) if load[0] == 6]
    extent = (count-1)*8192 + 4
    require(base % 8192 == 0 and (disk, size) == (0, extent), (name, base, disk, size))
    require(len(raw) < 128*1024, "BSS alignment gaps consumed file space")
    file_offset, = struct.unpack_from("<Q", raw, phdr+8)
    first, = named_sections(raw, ".bss.arena" if same else ".bss.slot0")
    last, = named_sections(raw, ".bss.arena" if same else f".bss.slot{count-1}")
    require(last == first + (0 if same else 64*(count-1)), "wrong number of section headers")
    for row in range(first, last+1, 64):
        addr = base + (row-first)//64*8192
        fields = struct.unpack_from("<I4Q", raw, row+4)
        require(fields == (8, 3, addr, file_offset, extent if same else 4), (name, fields))
        require(struct.unpack_from("<Q", raw, row+48)[0] == 8192, (name, row))
    for i, tool in enumerate(linkers):
        other = Path(f"{name}-{i}")
        run(*tool, "-o", other, obj)
        execute(other, 42)


def check_wide_bss(ref, linkers, loads):
    for same in (True, False):
        many_wide(ref, linkers, loads, same)
    # Interleave two alignment classes with the same name. Keep the
    # ordinary inputs together and skip the hole before the wide load.
    obj = assemble("bss-order", """
        .globl _start, one, two, three, four, five
        _start:
            mov one(%rip),%edi
            add two(%rip),%edi
            add three(%rip),%edi
            add four(%rip),%edi
            add five(%rip),%edi
            mov $60,%eax
            syscall
        .section .bss.x,"aw",@nobits,unique,1
        .balign 8192
        one: .skip 4
        .section .bss.x,"aw",@nobits,unique,2
        two: .skip 4
        .section .bss.x,"aw",@nobits,unique,3
        .balign 32768
        three: .skip 4
        .section .bss.big,"aw",@nobits
        .balign 16384
        four: .skip 4
        .section .bss.x,"aw",@nobits,unique,4
        .balign 64
        five: .skip 4
    """)
    image = Path("wide-bss")
    run(ref, "-o", image, obj)
    execute(image, 0)
    run(ref, "--check", image, obj)
    raw = image.read_bytes()
    table = symbols(image)
    a, b, c, d, e = (table[k][0] for k in ("one", "two", "three", "four", "five"))
    require(e == b+64 and e+4096 < a and a % 32768 == 0, table)
    require(c == a+32768 and d == c+16384, table)
    [small, wide] = [load for load in loads(raw) if load[0] == 6]
    require(small[2:] == (b, 0, 68) and wide[2:] == (a, 0, d+4-a), (small, wide))
    require(len(list(named_sections(raw, ".bss.x"))) == 2, "split repeated BSS class")
    for i, tool in enumerate([[ref], *linkers]):
        out = Path(f"wide-order-{i}")
        run(*tool, "-o", out, obj)
        execute(out, 0)
        run(ref, "--audit", out, obj)
        run(ref, "--audit-stripped", without_sections(out.read_bytes()), obj)
    changes = 0
    for off, fmt, value, reason in [
        (4, "I", 4, "load permissions"),
        (40, "Q", d+3-a, "unmapped zero-fill contribution"),
        (32, "Q", 1, "unmapped zero-fill contribution"),
        (8, "Q", (len(raw) + 4095) // 4096 * 4096, "expected static PT_LOAD layout"),
    ]:
        damaged = bytearray(raw)
        struct.pack_into("<"+fmt, damaged, wide[1]+off, value)
        Path("wide-damaged").write_bytes(damaged)
        run(ref, "--audit", "wide-damaged", obj, failure=reason)
        run(ref, "--audit-stripped", without_sections(damaged), obj, failure="load map")
        fixed = Path(f"wide-repaired-{off}")
        run(ref, "--repair", "wide-damaged", "-o", fixed, obj)
        require(fixed.read_bytes() == raw, ("BSS header repair", off))
        changes += 1
    return 3*len(linkers), changes
