"""RV64 file attributes, ABI conflicts and register-use restrictions."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import stripped
from link_arch_base import integer
from link_arch_tools import execute, reference, reject, word
from link_reference_tools import require, run, symbol_table_header


def altered(obj, patch):
    data = bytearray(Path(obj).read_bytes())
    _, rows = symbol_table_header(data)
    [row] = [r for r in rows if struct.unpack_from("<I", data, r+4)[0] == 0x70000003]
    start, size = struct.unpack_from("<QQ", data, row+24)
    patch(data, start, start+size)
    Path("altered.o").write_bytes(data)
    return "altered.o"


def attributes(args):
    qemu = shutil.which("qemu-riscv64")
    flags = ["--relax-gp", "--defsym=__global_pointer$=0x700000", "--defsym=amount=0x70002a"]

    def check(name, *objs, short=True):
        inputs = [*flags, "--gc-sections", *objs]
        raw, names = reference(args.ref, name, 243, inputs)
        code = word(raw, names["lo"])
        require(names["lo"]-names["hi"] == (0 if short else 4) and
                code >> 15 & 31 == (3 if short else 10), "incorrect x3 usage")
        Path("bare").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "bare", *inputs)
        if qemu:
            execute(qemu, name, 42)

    def main(tag, init):
        return integer(args, "gp-"+str(tag), f"""
.attribute 16, {tag}
.globl _start,hi,lo
_start:
.option push
.option norelax
    {init}
.option pop
hi: lui a0,%hi(amount)
lo: addi a0,a0,%lo(amount)
    andi a0,a0,255
    li a7,93
    ecall
""")

    def extra(name, tag, value):
        return integer(args, name, f"""
.attribute {tag}, {value}
.section .rodata,"a",%progbits
.globl {name}
{name}: .word 0
""")

    init = "lla gp,__global_pointer$"
    unknown = main(0, init)
    gp = main(1, init)
    check("attr-fixed", unknown)
    check("gp", gp)
    for tag in [2, 3, 1024]:
        # Reading gp for a shortened address would return 43.
        check(f"platform-{tag}", main(tag, "li gp,1"), short=False)
    shadow = extra("shadow", 16, 2)
    check("shadow-mixed", unknown, shadow, short=False)
    run(args.ref, "--audit", "attr-fixed", *flags, "--gc-sections", unknown, shadow,
        failure="uncaught exception")
    reject(args.ref, "incompatible RISC-V x3 usage", *flags, gp, shadow)
    reject(args.ref, "incompatible RISC-V x3 usage", *flags, unknown, extra("tmp", 16, 3))
    reject(args.ref, "incompatible RISC-V stack alignment", *flags, gp, extra("align", 4, 32))
    run("ar", "rcs", "libusage.a", shadow)
    check("lazy", gp, "libusage.a")
    reject(args.ref, "incompatible RISC-V x3 usage", *flags, gp, "--whole-archive", "libusage.a")
    a6c, a6s, a7 = [extra(f"atom{i}", 14, i) for i in [1, 2, 3]]
    check("mixed-a6", gp, a6s, a6c)
    check("mixed-a7", gp, a7, a6s)
    for first, last in [(a6c, a7), (a7, a6c)]:
        reject(args.ref, "incompatible RISC-V atomics ABI", *flags, gp, first, a6s, last)

    # Alter the final tag, independently of the compiler's ISA string.
    def change(data, start, stop):
        require(data[stop-2:stop] == bytes([16, 1]), "unexpected attribute order")
        data[stop-2] = 64

    check("optional", altered(gp, change))
    for reason, patch in [
            ("invalid RISC-V attribute section", lambda b, p, q: b.__setitem__(p, 0)),
            ("invalid RISC-V vendor size", lambda b, p, q: struct.pack_into("<I", b, p+1, q-p)),
            ("invalid RISC-V file attributes", lambda b, p, q: b.__setitem__(p+11, 2)),
            ("unknown mandatory RISC-V attribute", lambda b, p, q: b.__setitem__(q-2, 18)),
            ("truncated RISC-V attribute", lambda b, p, q: b.__setitem__(q-1, 128)),
            ("unknown RISC-V x3 usage", lambda b, p, q: b.__setitem__(q-1, 4))]:
        reject(args.ref, reason, *flags, altered(gp, patch))
    print("RISC-V gp eligibility, stack alignment, atomic ABI and attribute bounds passed")
