"""RV64 canonical ISA union, ELF metadata and independent producer checks."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import stripped
from link_arch_tools import assemble, execute, reference, reject
from link_reference_tools import named_sections, require, run

ATTRIBUTES = 0x70000003


def record(isa, before=b"", after=b""):
    tags = before + b"\5" + isa + b"\0" + after
    return b"A" + struct.pack("<I", len(tags)+15) + b"riscv\0\1" + struct.pack("<I", len(tags)+5) + tags


def replace(obj, name, data):
    image = bytearray(Path(obj).read_bytes())
    [row] = named_sections(image, ".riscv.attributes")
    struct.pack_into("<QQ", image, row+24, len(image), len(data))
    Path(name).write_bytes(image + data)
    return name


def info(image):
    [row] = named_sections(image, ".riscv.attributes")
    kind, flags, addr, off, size, link, tag, align, step = struct.unpack_from("<I4Q2I2Q", image, row+4)
    require((kind, flags, addr, link, tag, align, step) == (ATTRIBUTES, 0, 0, 0, 0, 1, 0), "attributes row")
    return row, off, image[off:off+size]


def metadata(args):
    qemu = shutil.which("qemu-riscv64")

    def obj(name, march, text):
        return assemble(args.clang, "riscv64", name, text, "-march="+march, "-mabi=lp64")

    start = obj("attr-start", "rv64im", ".globl _start\n_start: call answer\nli a7,93\necall")
    answer = obj("attr-answer", "rv64ic", ".globl answer\nanswer: li a0,42\nret")
    # Older Clang emits only M and C. Keep every explicitly advertised subset.
    names = b"rv64i2p1_m2p0_c2p0"
    for path, extension in [(start, b"_zmmul1p0"), (answer, b"_zca1p0")]:
        if extension in info(Path(path).read_bytes())[2]:
            names += extension

    def check(name, inputs, data, declared=False):
        image, _ = reference(args.ref, name, 243, inputs)
        row, off, actual = info(image)
        require(actual == data, (name, data, actual))
        count, = struct.unpack_from("<H", image, 56)
        programs = [struct.unpack_from("<II6Q", image, 64+i*56) for i in range(count)]
        views = [p for p in programs if p[0] == ATTRIBUTES]
        expect = [(ATTRIBUTES, 4, off, 0, 0, len(data), len(data), 1)]
        require(views == ([] if declared else expect), (name, views))
        for kind, _, pos, _, _, size, _, _ in programs:
            if kind == 1:
                require(pos+size <= off, "attributes overlap a load")
        if qemu:
            execute(qemu, name, 42)
        Path("bare").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "bare", *inputs)
        return image, row, off

    inputs = [start, answer]
    data = record(names)
    raw, row, off = check("attr-mix", inputs, data)
    check("attr-reverse", inputs[::-1], data)
    for tool in [args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
        if tool:
            run(tool, "-static", "-z", "separate-code", "-o", "attributes-external", *inputs)
            run(args.ref, "--audit", "attributes-external", *inputs)
            if qemu:
                execute(qemu, "attributes-external", 42)

    count, = struct.unpack_from("<H", raw, 56)
    ph = 64 + (count-1)*56
    for pos in [row+4, row+8, row+24, row+48, off, off+1, off+12, off+data.index(b"_m")+1, ph+8, ph+32]:
        changed = bytearray(raw)
        changed[pos] ^= 1
        Path("attr-corrupt").write_bytes(changed)
        run(args.ref, "--check", "attr-corrupt", *inputs, failure="does not satisfy")
        run(args.ref, "--audit", "attr-corrupt", *inputs, failure="uncaught exception")
        if pos == off:
            # Section contents are outside the load contract in a stripped audit.
            Path("attr-bare").write_bytes(stripped(changed))
            run(args.ref, "--audit-stripped", "attr-bare", *inputs)

    # PT_NOTE must still describe the real allocated note when the
    # RISC-V file attributes add an independent non-load segment.
    note = obj("attr-note", "rv64im", """
.globl _start,stamp
_start:
    lla t0,stamp
    lw a0,16(t0)
    li a7,93
    ecall
.section .note.features,"a",@note
.p2align 2
stamp:
    .word 4,4,42
    .asciz "rv6"
    .word 42
""")
    image, _, _ = check("with-note", ["--gc-sections", note], info(Path(note).read_bytes())[2])
    [header] = named_sections(image, ".note.features")
    code, flags, addr, off, size = struct.unpack_from("<I4Q", image, header+4)
    count, = struct.unpack_from("<H", image, 56)
    require((code, flags, size) == (7, 2, 20) and
            (4, 4, off, addr, addr, size, size, 4) in
            [struct.unpack_from("<II6Q", image, 64+i*56) for i in range(count)],
            "missing PT_NOTE next to ISA attributes")
    Path("attr.ld").write_text("PHDRS { rx PT_LOAD FLAGS(5); }\n"
                               "SECTIONS { . = 0x440000; .text : { *(.text*) } :rx }\n")
    check("attr-script", ["-T", "attr.ld", *inputs], data, True)
    # Cross a ULEB128 boundary, select A6C with A6S, and take the newest
    # whole version, even if the less recent major has a larger minor.
    a = replace(start, "isa-a.o", record(b"rv64i2p0m2p9_zba1p0_zve32x1p0_xpip1p0",
                                        b"\4\20", b"\6\1\10\1\12\12\16\2\20\200\10"))
    b = replace(answer, "isa-b.o", record(b"rv64i2p1_c2p0_m3p0_zicsr2p0_zba1p1_svinval1p0",
                                          after=b"\6\0\10\1\12\15\16\1\20\200\10"))
    expected = record(b"rv64i2p1_m3p0_c2p0_zicsr2p0_zba1p1_zve32x1p0_svinval1p0_xpip1p0",
                      b"\4\20", b"\6\1\10\1\12\15\16\1\20\200\10")
    for idx, files in enumerate([[a, b], [b, a]]):
        check("combined-"+str(idx), files, expected)
    extra = obj("attr-member", "rv64ia", ".globl extra\nextra: ret")
    member = replace(extra, "new-member.o", record(b"rv64i2p1_a2p1_xtest1p0"))
    run("ar", "rcs", "libextra.a", member)
    check("lazy-attrs", [*inputs, "libextra.a"], data)
    check("forced-attrs", ["--gc-sections", *inputs, "--whole-archive", "libextra.a"],
          record(names.replace(b"_c", b"_a2p1_c", 1) + b"_xtest1p0"))
    for isa, error in [
        (b"rv32i2p1", "expected RV64"),
        (b"rv64", "empty RISC-V extension"),
        (b"rv64e2p0", "expected RV64I"),
        (b"rv64i2p0e2p0", "expected RV64I"),
        (b"rv64i2p1_m2p0_m2p1", "duplicate RISC-V ISA extension"),
        (b"rv64i2p1_zfoo", "expected explicit RISC-V ISA version"),
        (b"rv64i2p1_zfoo3p", "invalid RISC-V minor version"),
        (b"rv64i2p1_xa18446744073709551616p0", "oversize RISC-V ISA version"),
        (b"rv64i2p1_x\xff1p0", "non-ASCII RISC-V ISA"),
    ]:
        reject(args.ref, error, start, replace(answer, "invalid.o", record(isa)))
    print("RV64 ISA version union, canonical ordering, attributes headers and archive selection passed")
