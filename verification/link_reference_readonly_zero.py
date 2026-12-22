"""Static read-only NOBITS input and Linux's last file page."""

from pathlib import Path
import shutil
import struct

from link_reference_ordinary import check_row
from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def loads(data):
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    for pos in range(phoff, phoff + count*56, 56):
        if struct.unpack_from("<I", data, pos)[0] == 1:
            yield pos, struct.unpack_from("<IQQQQQQ", data, pos+4)


def last_page(ref, path, inputs):
    """Move the reservation 32 bytes inside an otherwise anonymous page."""
    data = bytearray(path.read_bytes())
    syms = symbols(path)
    base = syms["reserved"][0]
    [(header, (flags, _, _, _, file_size, size, _))] = [
        row for row in loads(data) if row[1][2] == base]
    require(flags == 4 and file_size == 0 and size == 4608, (flags, file_size, size))
    end = (len(data) + 4095) // 4096 * 4096
    data.extend(bytes(end - len(data)) + bytes([3])*4096)
    struct.pack_into("<Q", data, header+8, end)
    struct.pack_into("<Q", data, header+40, size+32)
    row = check_row(data, "reserved", ".readonly.reserve", 8, 2)
    struct.pack_into("<Q", data, row+16, base+32)
    struct.pack_into("<Q", data, symbol_position(data, "reserved")+8, base+32)
    entry = syms["_start"][0]
    disp = at(data, entry)+3
    require(data[disp-3:disp] == b"\x0f\xb6\x3d", "expected movzbl reserved(%rip),%edi")
    struct.pack_into("<i", data, disp, base+32-(entry+7))
    control = Path("inside-anonymous-page")
    control.write_bytes(data)
    for mode in ("--audit", "--audit-stripped"):
        run(ref, mode, control, *inputs)

    # The only difference is now p_filesz. A read-only file mapping
    # exposes bytes after p_filesz on its partial final page.
    struct.pack_into("<Q", data, header+32, 1)
    damaged = Path("unsafe-readonly-tail")
    damaged.write_bytes(data)
    for mode in ("--audit", "--audit-stripped"):
        run(ref, mode, damaged, *inputs, failure="observed bytes")


def check_readonly_zero(ref, producers):
    ordinary = assemble("readonly-zero", """
        .globl _start
        _start:
            movzbl reserved(%rip),%edi
            add $42,%edi
            mov $60,%eax
            syscall
        .section .readonly.reserve,"a",@nobits
        .p2align 5
        .globl reserved
        .type reserved,@object
        reserved: .skip 4608
        .size reserved,.-reserved
    """)
    for tool, path in images(ref, producers, "readonly-zero", [ordinary], 42):
        stripped(ref, path, [ordinary])
        check_row(path.read_bytes(), "reserved", ".readonly.reserve", 8, 2)
        if tool == ref:
            last_page(ref, path, [ordinary])

    use = assemble("readonly-start", """
        .globl _start
        _start:
            mov value(%rip),%edi
            add reserved(%rip),%edi
            add reserved+8192(%rip),%edi
            mov $60,%eax
            syscall
        .section .rodata,"a",@progbits
        .globl value
        value: .long 42
    """)
    member = assemble("readonly-wide", """
        .section .readonly.reserve,"a",@nobits
        .p2align 16
        .globl reserved
        reserved: .skip 8196
    """)
    run("ar", "rcs", "readonly.a", member)
    inputs = ["--gc-sections", use, "readonly.a"]
    outputs = images(ref, producers, "readonly-wide", inputs, 42)
    if shutil.which("ld.lld"):
        path = Path("lld-readonly-wide")
        run("ld.lld", "-static", "-o", path, *inputs)
        execute(path, 42)
        run(ref, "--audit", path, *inputs)
        outputs.append(("ld.lld", path))
    for tool, path in outputs:
        stripped(ref, path, inputs)
        require(symbols(path)["reserved"][0] % 65536 == 0, "lost over-alignment")
        if tool == ref:
            data = path.read_bytes()
            check_row(data, "reserved", ".readonly.reserve", 8, 2)
            require(len(data) < 65536, "alignment gap stored in output")
    executable = assemble("readonly-exec", """
        .section .exec.reserve,"ax",@nobits
        .globl reserved
        reserved: .skip 8196
    """)
    run(ref, "-o", "bad-exec", use, executable, failure="expected ordinary")
    print("Read-only NOBITS, anonymous pages and partial file tail audits passed")
