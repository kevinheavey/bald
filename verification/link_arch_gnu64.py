"""Real GNU frame labels and PowerPC64 absolute TOC setup, when installed."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage
from link_arch_cross import program
from link_arch_frames import frame_section
from link_reference_tools import at, run


POWER = """
.abiversion 2
.globl _start, add
.type _start, @function
_start:
  addis 2, 12, .TOC.-_start@ha
  addi 2, 2, .TOC.-_start@l
.localentry _start, .-_start
  bl worker
  nop
  li 0, 1
  sc
.type add, @function
add:
  addi 3, 3, 2
  blr
"""

LOONG = """
.globl _start, add
_start:
  bl worker
  addi.d $a7, $zero, 93
  syscall 0
.type add, %function
add:
  addi.d $a0, $a0, 2
  jr $ra
"""

WORKER = """
__attribute__((visibility("hidden"))) const volatile int answer = 39;
extern int add(int);
int worker(void) { return add(answer) + 1; }
"""


def gnu_cross(args):
    for target, qemu, machine, entry in [
        ("powerpc64le", "ppc64le", 21, POWER),
        ("loongarch64", "loongarch64", 258, LOONG),
    ]:
        prefix = target + "-linux-gnu-"
        gcc = shutil.which(prefix + "gcc") or shutil.which(prefix + "gcc-14")
        ld = shutil.which(prefix + "ld")
        if not gcc or not ld:
            print("Skipping", target, "GNU comparison without cross GCC and ld")
            continue
        start = target + "-gnu-start.o"
        run(gcc, "-c", "-x", "assembler", "-", "-o", start, source=entry)
        for variant in ["pic", "no-pic", "frame"]:
            frame = variant == "frame"
            stem = target + "-gnu-" + variant
            code = stem + ".o"
            run(gcc, "-O2", "-ffreestanding", "-fPIC" if variant == "pic" else "-fno-pic",
                "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
                "-c", "-x", "c", "-", "-o", code, source=WORKER)
            for mode in ["--relax", "--no-relax"]:
                path = stem + mode
                opts = [mode, start, code]
                program(args, qemu, machine, path, opts, frame=frame, gnu=ld)
                disk = Path(path + ".gnu").read_bytes()
                pc = struct.unpack_from("<Q", disk, 24)[0]
                if frame:
                    _, first, _ = frame_section(disk)
                    for off in [first+12, first+28, first+32]:
                        bad = bytearray(disk)
                        bad[off] ^= 1
                        Path("bad-frame").write_bytes(bad)
                        run(args.ref, "--audit", "bad-frame", *opts, failure="uncaught exception")
                else:
                    audit_damage(args.ref, opts, disk, [at(disk, pc), at(disk, pc+2), at(disk, pc+4)])
        print(target, "GCC cross-object calls, PIC, unwind tables and GNU ld audits passed")
