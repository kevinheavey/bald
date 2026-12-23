"""ROM overlays for bare-metal AArch64 and RV64 images.

Resident code copies each member from its load address to the shared run
address, makes the page executable and calls it."""

from pathlib import Path
import shutil

from link_arch_tools import assemble, run
from link_reference_overlay import TABLE
from link_reference_overlay_switch import boot
from link_reference_phdr import without_sections
from link_reference_tools import require, symbols

AARCH64 = r"""
    .macro protect access
        mov w0, #0x420000
        mov w1, #4096
        mov w2, #\access
        mov w8, #226
        svc #0
        cbnz w0, failed
    .endm
    .macro switch member, entry, result
        protect 3
        mov w3, #0x420000
        adrp x4, __load_start_\member
        add x4, x4, :lo12:__load_start_\member
        adrp x5, __load_stop_\member
        add x5, x5, :lo12:__load_stop_\member
    1:  ldr w6, [x4], #4
        str w6, [x3], #4
        cmp x4, x5
        b.lo 1b
        mov w3, #0x420000
        dc cvau, x3
        dsb ish
        ic ivau, x3
        dsb ish
        isb
        protect 5
        bl \entry
        cmp w0, #\result
        b.ne failed
    .endm
    .globl _start, afunc, bfunc, value
    _start:
        switch fast, afunc, 33
        switch slow, bfunc, 47
        switch fast, afunc, 33
        mov w0, #42
        b leave
    failed:
        mov w0, #1
    leave:
        mov w8, #93
        svc #0
    .section .fast,"ax",@progbits
    afunc: adrp x1, value
        ldr w0, [x1, :lo12:value]
        ret
    .section .slow,"ax",@progbits
    bfunc: adrp x1, value
        ldr w0, [x1, :lo12:value]
        add w0, w0, #14
        ret
    .section .last,"a",@progbits
    value: .long 33
"""
RISCV64 = r"""
    .macro protect access
        lui a0, 0x420
        lui a1, 1
        li a2, \access
        li a7, 226
        ecall
        bnez a0, failed
    .endm
    .macro switch member, entry, result
        protect 3
        lui a3, 0x420
        lui a4, %hi(__load_start_\member)
        addi a4, a4, %lo(__load_start_\member)
        lui a5, %hi(__load_stop_\member)
        addi a5, a5, %lo(__load_stop_\member)
    1:  lw a6, 0(a4)
        sw a6, 0(a3)
        addi a4, a4, 4
        addi a3, a3, 4
        bltu a4, a5, 1b
        fence.i
        protect 5
        call \entry
        li a1, \result
        bne a0, a1, failed
    .endm
    .globl _start, afunc, bfunc, value
    _start:
        switch fast, afunc, 33
        switch slow, bfunc, 47
        switch fast, afunc, 33
        li a0, 42
        j leave
    failed:
        li a0, 1
    leave:
        li a7, 93
        ecall
    .section .fast,"ax",@progbits
    afunc: lui a1, %hi(value)
        lw a0, %lo(value)(a1)
        ret
    .section .slow,"ax",@progbits
    bfunc: lui a1, %hi(value)
        lw a0, %lo(value)(a1)
        addi a0, a0, 14
        ret
    .section .last,"a",@progbits
    value: .long 33
"""


def overlays(args):
    script = Path("arch-overlay.ld")
    script.write_text("ENTRY(_start)\n" + TABLE.replace("0x430000", "0x530000"))
    for target, flags, source in (("aarch64", [], AARCH64), ("riscv64", ["-march=rv64i_zifencei", "-mabi=lp64"], RISCV64)):
        obj = assemble(args.clang, target, target + "-overlay", source, *flags)
        inputs = ["--gc-sections", "-T", script, obj]
        image = Path(target + "-overlay")
        run(args.ref, "-o", image, *inputs)
        run(args.ref, "--check", image, *inputs)
        table = symbols(image)
        require(table["afunc"][0] == table["bfunc"][0] == 0x420000, (target, table))
        gnu = shutil.which(target + "-linux-gnu-ld")
        images = [image]
        if gnu:
            images.append(Path(target + "-overlay-gnu"))
            run(gnu, "-z", "max-page-size=4096", "-o", images[1], *inputs)
        qemu = shutil.which("qemu-" + target) or shutil.which("qemu-" + target + "-static")
        for path in images:
            bare = without_sections(path.read_bytes())
            if qemu:
                boot(bare, 42, qemu)
            # GNU ld shortens RISC-V calls and adds a segment for attributes.
            if path != image and target == "riscv64":
                continue
            run(args.ref, "--audit", path, *inputs)
            run(args.ref, "--audit-stripped", bare, *inputs)
            data = bytearray(path.read_bytes())
            # A member that disagrees with its input fails either audit.
            at = data.index(b"\x00\x38\x00\x11" if target == "aarch64" else b"\x13\x05\xe5\x00")
            data[at+1] ^= 4
            Path("bad-overlay").write_bytes(data)
            run(args.ref, "--audit-stripped", "bad-overlay", *inputs, failure="invalid overlay payload")
    print("AArch64 and RV64 ROM overlays passed")
