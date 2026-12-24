"""Pack over-aligned initialized data and zero storage into bounded LOADs."""

from pathlib import Path
import shutil
import struct

from link_reference_phdr import without_sections
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


def many_wide(ref, linkers, loads, same, initialized):
    # A separate LOAD per contribution would exceed the 64 KiB table limit.
    count = 1172
    prefix, kind = (".data", "progbits") if initialized else (".bss", "nobits")
    name = "wide-" + kind + ("-equal" if same else "-distinct")
    text = f"""
        .globl _start
        _start:
            mov final(%rip),%edi
            add ${0 if initialized else 42},%edi
            mov $60,%eax
            syscall
    """

    def section(i):
        return prefix + (".arena" if same else f".slot{i}")

    pieces = []
    for i in range(count):
        pieces.append(f'.section {section(i)},"aw",@{kind},unique,{i+1}\n.balign 8192\n')
        if i == count-1:
            pieces.append("final: ")
        pieces.append(f".long {(i+1)*42 if i+1 != count else 42}\n" if initialized else ".skip 4\n")
    obj = assemble(name, text + "".join(pieces))
    image = Path(name)
    run(ref, "-o", image, obj)
    execute(image, 42)
    run(ref, "--check", image, obj)
    raw = image.read_bytes()
    segments = list(loads(raw))
    require([row[0] for row in segments] == [4, 5, 6], (name, len(segments)))
    _, phdr, base, disk, size = segments[-1]
    extent = (count-1)*8192 + 4
    require(base % 8192 == 0 and (disk, size) == (extent if initialized else 0, extent),
            (name, base, disk, size))
    require(len(raw) < disk + 128*1024, "unexpected file space outside data")
    file_offset, = struct.unpack_from("<Q", raw, phdr+8)
    first, = named_sections(raw, section(0))
    last, = named_sections(raw, section(count-1))
    require(last == first + (0 if same else 64*(count-1)), "wrong number of section headers")
    for row in range(first, last+1, 64):
        delta = (row-first)//64*8192
        fields = struct.unpack_from("<I4Q", raw, row+4)
        off = file_offset + (delta if initialized else 0)
        require(fields == (1 if initialized else 8, 3, base+delta, off, extent if same else 4),
                (name, fields))
        require(struct.unpack_from("<Q", raw, row+48)[0] == 8192, (name, row))
    if initialized:
        for i in range(count-1):
            pos = file_offset + i*8192
            require(raw[pos:pos+8192] == struct.pack("<I", (i+1)*42) + bytes(8188), (name, i))
    for i, tool in enumerate(linkers):
        other = Path(f"{name}-{i}")
        run(*tool, "-o", other, obj)
        execute(other, 42)


def check_wide_data(ref, loads):
    # The 64 KiB alignment can share a LOAD, but a much larger
    # alignment must not allocate the hole on disk.
    obj = assemble("data-order", """
        .globl _start, first, second, third, last
        _start:
            mov first(%rip),%edi
            add second(%rip),%edi
            add third(%rip),%edi
            add last(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.x,"aw",@progbits,unique,1
        .balign 8192
        first: .long 1
        .section .data.x,"aw",@progbits,unique,2
        .balign 1048576
        last: .long 32
        .section .data.x,"aw",@progbits,unique,3
        .balign 16384
        second: .long 2
        .section .data.y,"aw",@progbits
        .balign 65536
        third: .long 7
    """)
    image = Path("wide-data")
    run(ref, "-o", image, obj)
    execute(image, 42)
    run(ref, "--audit", image, obj)
    raw = image.read_bytes()
    run(ref, "--audit-stripped", without_sections(raw), obj)
    names = symbols(image)
    a, b, c, d = (names[key][0] for key in ["first", "second", "third", "last"])
    require(a % 16384 == 0 and b == a+16384 and d % 1048576 == 0, names)
    require(c % 65536 == 0 and d+4 < c < d+4+65536, names)
    narrow, wide = [load for load in loads(raw) if load[0] == 6]
    require(narrow[2:] == (a, 16388, 16388) and wide[2:] == (d, c-d+4, c-d+4), (narrow, wide))
    require(len(raw) < 128*1024 and len(list(named_sections(raw, ".data.x"))) == 2,
            "large alignment gap stored or wide siblings split")
    damaged = bytearray(raw)
    damaged[at(raw, b)] ^= 1
    Path("wrong-data").write_bytes(damaged)
    run(ref, "--audit", "wrong-data", obj, failure="observed bytes")
    run(ref, "--audit-stripped", without_sections(damaged), obj, failure="observed bytes")
    run(ref, "--repair", "wrong-data", "-o", "fixed-data", obj)
    require(Path("fixed-data").read_bytes() == raw, "wide data repair")
    return 1


def check_wide_count(ref, linkers, loads):
    # Alternate alignments immediately above and at the packing limit.
    # Every wide input shares its load with the following 64 KiB input.
    # Multiple aligned NOBITS rows still need only one zero-only load.
    count = 7
    code = [".globl _start", "_start:", "mov seed(%rip),%edi"]
    data = ['.section .data.seed,"aw"', "seed: .long 0"]
    for i in range(count):
        for name, width, value in [("wide", 17+i%3, 2), ("limit", 16, 4), ("zero", 18+i%2, 0)]:
            label = f"{name}{i}"
            code.append(f"add {label}(%rip),%edi")
            if name == "zero":
                data.append(f'.section .bss.{label},"aw",@nobits')
            elif name == "wide":
                data.append(f'.section .data.wide,"aw",@progbits,unique,{i+1}')
            else:
                data.append(f'.section .data.{label},"aw",@progbits')
            data.extend([f".p2align {width}", f"{label}: .long {value}"])
    obj = assemble("wide-count", "\n".join(code + ["mov $60,%eax", "syscall"] + data))
    for i, tool in enumerate([[ref], *linkers]):
        out = Path(f"wide-count-{i}")
        run(*tool, "-o", out, obj)
        execute(out, 42)
        run(ref, "--audit", out, obj)
        raw = out.read_bytes()
        run(ref, "--audit-stripped", without_sections(raw), obj)
        if i == 0:
            writable = [row for row in loads(raw) if row[0] == 6]
            require(len(writable) == count+2, ("wide LOAD count", writable))
            require(writable[0][3:] == (4, 4) and writable[-1][3] == 0, "seed and BSS")
            for _, _, addr, size, mem in writable[1:-1]:
                require(addr % 131072 == 0 and size == mem == 65536+4, "unexpected wide extent")
            # Only page rounding can separate two loads in the file.
            # The zero-only tail leaves the symbol table at that same offset.
            disk = 0
            for _, ph, _, size, _ in loads(raw):
                require(struct.unpack_from("<Q", raw, ph+8)[0] == disk, "unbudgeted file gap")
                disk += (size + 4095) // 4096 * 4096
            [sym] = named_sections(raw, ".symtab")
            require(struct.unpack_from("<Q", raw, sym+24)[0] == disk, "stored NOBITS tail")
            require(len(raw) < (count+1)*65536, "wide virtual holes stored in file")


def check_wide(ref, linkers, loads):
    for same in (True, False):
        for initialized in (True, False):
            many_wide(ref, linkers, loads, same, initialized)
    check_wide_count(ref, linkers, loads)
    changes = check_wide_data(ref, loads)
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
    strip_headers = "--strip-section-headers" in run("strip", "--help")
    producers = list(linkers)
    if lld := shutil.which("ld.lld"):
        producers.append([lld, "-static", "-e", "_start", "--build-id=none"])
    for i, tool in enumerate([[ref], *producers]):
        out = Path(f"wide-order-{i}")
        run(*tool, "-o", out, obj)
        execute(out, 0)
        run(ref, "--audit", out, obj)
        run(ref, "--audit-stripped", without_sections(out.read_bytes()), obj)
        if strip_headers:
            stripped = Path(f"wide-stripped-{i}")
            run("strip", "--strip-section-headers", "-o", stripped, out)
            run(ref, "--audit-stripped", stripped, obj)
            execute(stripped, 0)
    changes += check_zero_offset(ref, obj, raw, wide)
    for off, fmt, value, reason in [
        (4, "I", 4, "load permissions"),
        (40, "Q", d+3-a, "unmapped zero-fill contribution"),
        (32, "Q", 1, "unmapped zero-fill contribution"),
        # The first page behind the file is where a linker can put it, but not a later one.
        (8, "Q", (len(raw) + 4095) // 4096 * 4096 + 4096, "load map"),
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
    return 5*len(linkers) + len(producers), changes


def check_zero_offset(ref, obj, raw, wide):
    # Reproduce a stripped LLD-style LOAD even when GNU strip cannot
    # remove section headers. Extend only its anonymous prefix. Keep
    # every live address and the end of the mapping fixed.
    _, pos, addr, _, size = wide
    start = addr - 16384
    offset = start % 32768
    require(len(raw) < offset, "expected a file shorter than the BSS offset")
    good = bytearray(raw)
    struct.pack_into("<6Q", good, pos+8, offset, start, start, 0, size+addr-start, 32768)
    path = Path("wide-offset")
    path.write_bytes(good)
    path.chmod(0o755)
    execute(path, 0)
    run(ref, "--audit", path, obj)
    run(ref, "--audit-stripped", without_sections(good), obj)

    # A later congruent offset, unjustified alignment and a missing
    # file byte fail independently. A second anonymous LOAD cannot use
    # the same input as evidence for its own alignment.
    stack = pos + 56
    require(struct.unpack_from("<I", raw, stack)[0] == 0x6474e551, "expected final stack header")
    broken = []
    for field, value in [(8, offset+32768), (48, 65536), (32, 1)]:
        data = good.copy()
        struct.pack_into("<Q", data, pos+field, value)
        broken.append(data)
    unowned = good.copy()
    other = start + 2*65536
    struct.pack_into("<II6Q", unowned, stack, 1, 6, offset, other, other, 0, 32768, 32768)
    broken.append(unowned)
    for i, data in enumerate(broken):
        path.write_bytes(data)
        reason = "PT_LOAD layout" if i == 2 else "load map"
        run(ref, "--audit", path, obj, failure=reason)
        run(ref, "--audit-stripped", without_sections(data), obj, failure="load map")
    return len(broken)
