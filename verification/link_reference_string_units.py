"""ELF string layout and merge permission are independent attributes."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_sharing import section_row
from link_reference_static import images
from link_reference_tools import assemble, at, execute, require, run, symbols


def byte_strings(name, symbol, source):
    # GNU as 2.42 leaves sh_entsize zero for SHF_STRINGS without SHF_MERGE.
    # Give the valid fixtures one-byte units. irregular() tests zero separately.
    path = Path(assemble(name, source))
    data = bytearray(path.read_bytes())
    row = section_row(data, symbol)
    require(data[row+8] & 0x30 == 0x20, "expected unmerged strings")
    struct.pack_into("<Q", data, row+56, 1)
    path.write_bytes(data)
    return path


def distinct(ref, producers, flags):
    write = "movb $0, (%rcx)" if "w" in flags else ""
    main = assemble("strings-read", f"""
        .global _start
        _start:
            lea left(%rip), %rax
            lea right(%rip), %rcx
            xor %edi, %edi
            cmp %rcx, %rax
            je done
            {write}
            movzbl (%rax), %edi
        done: mov $60, %eax
            syscall
    """)
    strings = [byte_strings("strings-"+name, name, f"""
        .section labels,"{flags}",@progbits
        .global {name}
        {name}: .byte 42,0
    """) for name in ("left", "right")]
    args = ["--gc-sections", main, *strings]
    outputs = images(ref, producers, "strings-"+flags, args, 42)
    for _, path in outputs:
        stripped(ref, path, args)
        names = symbols(path)
        first, second = (names[name][0] for name in ("left", "right"))
        require(abs(first-second) >= 2, (path, names))
        data = bytearray(path.read_bytes())
        data[at(data, second)+1] ^= 1
        Path("bad-string-byte").write_bytes(data)
        run(ref, "--audit", "bad-string-byte", *args, failure="observed bytes")
        stripped(ref, "bad-string-byte", args, failure="observed bytes")
    if flags == "aS":
        change_permission(ref, args, outputs[0][1])
    return strings[0]


def change_permission(ref, args, original):
    # An edit to SHF_MERGE alone can change pointer equality. A repair
    # must acquire or release an entire contribution in either direction.
    pooled = args[:2]
    for name, obj in zip(("left", "right"), args[2:]):
        data = bytearray(Path(obj).read_bytes())
        data[section_row(data, name)+8] |= 16
        copy = Path("pool-"+name+".o")
        copy.write_bytes(data)
        pooled.append(copy)
    shared = Path("pooled-strings")
    run(ref, "-o", shared, *pooled)
    run(ref, "--check", shared, *pooled)
    execute(shared, 0)
    names = symbols(shared)
    require(names["left"][0] == names["right"][0], names)
    run(ref, "--audit", shared, *args, failure="observed bytes")
    stripped(ref, shared, args, failure="observed bytes")
    for old, inputs, fresh in [(original, pooled, shared), (shared, args, original)]:
        output = Path("fixed-"+fresh.name)
        run(ref, "--repair", old, "-o", output, *inputs)
        require(output.read_bytes() == fresh.read_bytes(), output)


def irregular(ref, label, obj, damaged):
    """SHF_MERGE and SHF_STRINGS never oblige a linker to pool. If the units
    do not add up, the section is copied like any other."""
    original = Path(obj).read_bytes()
    pos = section_row(original, "left")
    off, size = struct.unpack_from("<QQ", original, pos+24)
    edits = [(pos+56, struct.pack("<Q", n)) for n in (0, size+1, 2**64-1)]
    edits.extend((off+size-delta, b"\x01") for delta in damaged)
    # A custom section name admits either code or data. Exercise the
    # string rules directly, without failing a .rodata name check first.
    flags = original[pos+8]
    if flags & 1:
        edits.append((pos+8, bytes([flags | 0x10])))  # writable and mergeable
    else:
        edits.append((pos+8, bytes([flags | 4])))  # executable strings
    main = assemble("odd-main", """
        .global _start
        _start: movzbl left(%rip), %edi; mov $60,%eax; syscall
    """)
    for number, (start, replacement) in enumerate(edits):
        data = bytearray(original)
        data[start:start+len(replacement)] = replacement
        copy = Path(f"odd-{label}-{number}.o")
        copy.write_bytes(data)
        out = copy.with_suffix("")
        run(ref, "-o", out, main, copy)
        run(ref, "--check", out, main, copy)
        run(ref, "--audit", out, main, copy)
        execute(out, 42)
        image = out.read_bytes()
        place = at(image, symbols(out)["left"][0])
        require(image[place:place+size] == data[off:off+size], (out, "string bytes"))


def check_string_units(ref, producers):
    for flags in ("aS", "awS"):
        irregular(ref, flags, distinct(ref, producers, flags), [1])

    # An empty contribution keeps its label. The byte preceding it in
    # the object is not part of the table and need not be a terminator.
    empty = byte_strings("no-characters", "left", """
        .global _start, left
        _start: lea left(%rip), %rax; xor %edi, %edi; test %rax, %rax; je done
        mov $42, %edi
        done: mov $60, %eax; syscall
        .byte 127
        .section labels,"aS",@progbits
        left:
    """)
    for _, path in images(ref, producers, "no-characters", [empty], 42):
        stripped(ref, path, [empty])

    main = assemble("read-wide", """
        .global _start
        _start: movzbl left(%rip), %edi; mov $60,%eax; syscall
    """)
    for width in (3, 16, 32):
        obj = assemble("wide-characters", f"""
            .section wide,"aMS",@progbits,{width}
            .global left
            left: .byte 42
            .zero {2*width-1}
        """)
        args = [main, obj]
        for _, path in images(ref, producers, f"characters-{width}", args, 42):
            stripped(ref, path, args)
        # An individual zero byte is insufficient. The first, middle
        # and last bytes of the terminating character must all be zero.
        irregular(ref, width, obj, [1, 1+width//2, width])
    print("Unpooled read-only and writable ELF strings and wide code units passed")
