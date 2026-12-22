"""A veneer can open alignment gaps even after inputs with no branch."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, damage, distant, execute, reference, reject, word
from link_arch_veneers import target
from link_reference_tools import at, require, run


def continuations(args):
    def obj(name, body):
        return assemble(args.clang, "aarch64", "chain-" + name,
                        f'.section .text.{name},"ax",%progbits\n' + body)

    # The first two inputs end exactly on a 64-byte boundary. Each
    # form of growth shifts both of them, leaving the third aligned.
    finish = obj("finish", """
.p2align 6
.globl resume
resume: mov w8,#93
    svc #0
""")
    Path("chain.ld").write_text("""
SECTIONS {
  . = 0x410000;
  .entry : { *(.text.first) *(.text.middle) }
  .resume : { *(.text.finish) }
  . = 0x21000000;
  .far : { *(.text.far) }
}
""")
    qemu = shutil.which("qemu-aarch64")
    for kind, growth in [("call", 24), ("jump", 16), ("leading", 32)]:
        extra = []
        if kind == "leading":
            extra = ["--extend-branches"]
            body = """
    mov w0,#42
    adr x8,middle
    tbz w0,#1,far
    b 1f
    .space 32768
1:  nop
    nop
"""
            size = 40
        else:
            op = "bl" if kind == "call" else "b"
            body = f"adr x8,middle\n    {op} far"
            size = 56
        first = obj("first", ".globl _start\n_start: " + body)
        far = obj("far", f"""
.globl far
.type far,%function
far: mov w0,#42
    {"br x8" if kind == "jump" else "ret"}
""")
        middle = obj("middle", f"""
.globl middle
middle: adr x7,resume
    .rept {size//4-1}
    nop
    .endr
""")
        name = "chain-" + kind
        inputs = ["-T", "chain.ld", "--gc-sections", *extra, finish, first, middle, far]
        raw, syms = reference(args.ref, name, 183, inputs)
        end = syms["middle"] + size
        require(syms["resume"] - end == 64-growth and word(raw, end) >> 26 == 5 and
                target(raw, end) == syms["resume"], "lost a displaced continuation")
        Path("chain-stripped").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "chain-stripped", *inputs)
        damage(args.ref, inputs, raw, end)
        audit_damage(args.ref, inputs, raw, [at(raw, end)])
        if qemu:
            execute(qemu, name, 42)

        if kind == "call":
            Path("chain-limit.ld").write_text(Path("chain.ld").read_text().replace(
                "0x410000", "0xfffffc0"))
            reject(args.ref, "unreachable AArch64 continuation", "-T", "chain-limit.ld",
                   "--gc-sections", distant(finish, 1 << 28), first, middle, far)
    print("AArch64 sequential paths across displaced inputs and alignment limits passed")
