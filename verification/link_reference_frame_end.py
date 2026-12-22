"""The four-byte terminator in GCC crtend objects."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


def check_frame_end(ref, producers):
    start = assemble("read-frame-end", """
        .globl _start
        _start:
            mov __FRAME_END__(%rip),%edi
            add $42,%edi
            mov $60,%eax
            syscall
    """)
    marker = assemble("frame-end", """
        .section .eh_frame,"a",@progbits
        .p2align 2
        .globl __FRAME_END__
        .type __FRAME_END__,@object
        __FRAME_END__: .long 0
    """)
    args = [start, marker]
    for tool, path in images(ref, producers, "frame-end", args, 42):
        data = path.read_bytes()
        off = at(data, symbols(path)["__FRAME_END__"][0])
        require(data[off:off+4] == bytes(4), path)
        stripped(ref, path, args)
        for i in range(4):
            bad = bytearray(data)
            bad[off+i] = 1
            Path("wrong-frame").write_bytes(bad)
            run(ref, "--audit", "wrong-frame", *args, failure="observed bytes")
            stripped(ref, "wrong-frame", args, failure="observed bytes")
            if tool == ref:
                run(ref, "--check", "wrong-frame", *args, failure="image does not satisfy")

    run("as", "--64", "-mrelax-relocations=no", "-o", "frame-got.o", source="""
        .globl _start
        _start:
            xor %ecx,%ecx
            or __FRAME_END__@GOTPCREL(%rip),%rcx
            mov (%rcx),%edi
            add $42,%edi
            mov $60,%eax
            syscall
        .section .note.GNU-stack,"",@progbits
    """)
    got = ["frame-got.o", marker]
    for _, path in images(ref, producers, "frame-end-got", got, 42):
        stripped(ref, path, got)

    entry = assemble("simple-entry", """
        .globl _start
        _start: mov $42,%edi; mov $60,%eax; syscall
    """)
    for name in ("crtend.o", "crtendS.o"):
        crt = run("gcc", "-print-file-name="+name).strip()
        images(ref, producers, name, [entry, crt], 42)

    data = Path(marker).read_bytes()
    [row] = named_sections(data, ".eh_frame")
    offset, = struct.unpack_from("<Q", data, row+24)
    changes = [(row+32, size) for size in (1, 2, 3, 5, 8)]
    changes += [(offset+i, 1) for i in range(4)]
    changes += [(row+8, 3)]
    for pos, value in changes:
        bad = bytearray(data)
        bad[pos] = value
        Path("bad-end.o").write_bytes(bad)
        reason = "expected ordinary code" if pos == row+8 else "unwind record"
        run(ref, "-o", "bad-frame", start, "bad-end.o", failure=reason)
        require(not Path("bad-frame").exists(), pos)

    # The entry size has no meaning for a section that is not mergeable.
    sized = bytearray(data)
    sized[row+56] = 4
    Path("sized-end.o").write_bytes(sized)
    run(ref, "-o", "sized-frame", start, "sized-end.o")
    execute(Path("sized-frame"), 42)

    relocated = assemble("relocated-end", """
        .section .eh_frame,"a",@progbits
        .long _start
    """)
    run(ref, "-o", "bad-frame", entry, relocated, failure="unwind record")
    print("GCC crtend markers, loaded bytes and malformed frame records passed")
