"""A BL at the end of an input can return across an inserted veneer."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, damage, distant, execute, reference, word
from link_arch_veneers import target
from link_reference_tools import at, require, run, symbols


def returns(args):
    def obj(name, src):
        return assemble(args.clang, "aarch64", "return-" + name, src)

    def audit(name, inputs, bad=False):
        reason = "uncaught exception" if bad else None
        run(args.ref, "--audit", name, *inputs, failure=reason)
        Path("return-stripped").write_bytes(stripped(Path(name).read_bytes()))
        run(args.ref, "--audit-stripped", "return-stripped", *inputs, failure=reason)

    callee = obj("callee", """
.section .text.far,"ax",%progbits
.globl far
.type far,%function
far:
    mov w0,#42
    ret
""")
    Path("return.ld").write_text("""
SECTIONS {
  . = 0x410000;
  .text : { *(.text.call) *(.text.resume) }
  . = 0x21000000;
  .far : { *(.text.far) }
}
""")
    Path("return-split.ld").write_text("""
SECTIONS {
  . = 0x410000;
  .caller : { *(.text.call) }
  .resume : { *(.text.resume) }
  . = 0x21000000;
  .far : { *(.text.far) }
}
""")
    qemu = shutil.which("qemu-aarch64")
    for power in [2, 4, 6]:
        # Arrange for the next executable input to follow the original
        # call exactly. Recompute the gap after adding a literal veneer.
        size = max(8, 1 << power)
        caller = obj("call" + str(power), f"""
.section .text.call,"ax",%progbits
.globl _start
_start:
    adr x1,resume
    .rept {size//4-2}
    nop
    .endr
    bl far
""")
        resume = obj("resume" + str(power), f"""
.section .text.resume,"ax",%progbits
.p2align {power}
.globl resume
resume:
    mov w8,#93
    svc #0
""")
        for i, options in enumerate([[], ["--no-relax"], ["--extend-branches"]]):
            name = f"return-{power}-{i}"
            script = "return-split.ld" if i == 1 else "return.ld"
            inputs = ["-T", script, "--gc-sections", *options, resume, caller, callee]
            image, labels = reference(args.ref, name, 183, inputs)
            lr = labels["_start"] + size
            via = target(image, lr-4)
            require(word(image, lr-4) >> 26 == 37 and via == lr+8, "lost BL")
            require(word(image, lr) >> 26 == 5 and target(image, lr) == via+16,
                    "return address enters a veneer")
            end = via+16
            fields = [lr, via, via+4, via+8]
            if end != labels["resume"]:
                require(word(image, end) >> 26 == 5 and target(image, end) == labels["resume"],
                        "return enters alignment padding")
                fields.append(end)
            audit(name, inputs)
            damage(args.ref, inputs, image, *fields)
            audit_damage(args.ref, inputs, image, [at(image, pc) for pc in fields])
            if qemu:
                execute(qemu, name, 42)
        if power == 2:
            other_placements(args, caller, resume, audit)
    # Without a script, enter this caller across the NOP introduced
    # by eight-byte alignment. The last BL returns across both bodies.
    prefix = obj("prefix", ".globl _start\n_start: adr x7,caller")
    calls = obj("multi", """
.globl caller
caller:
    adr x1,resume
    bl first
    bl second
""")
    finish = obj("finish", ".globl resume\nresume: mov w8,#93\nsvc #0")
    both = obj("both", """
.section .text.far,"ax",%progbits
.globl first,second
.type first,%function
.type second,%function
first:
    mov w0,#21
    ret
second:
    add w0,w0,#21
    ret
""")
    inputs = ["--gc-sections", prefix, calls, finish, distant(both, 1 << 28)]
    image, labels = reference(args.ref, "return-multi", 183, inputs)
    start, pc = labels["_start"], labels["caller"]
    require(pc == start+8 and word(image, start+4) == 0xd503201f, "caller alignment")
    first, second = target(image, pc+4), target(image, pc+8)
    require(target(image, pc+12) == first+16 and
            target(image, first+16) == second+16 == labels["resume"], "broken guard chain")
    audit("return-multi", inputs)
    audit_damage(args.ref, inputs, image,
                 [at(image, addr) for addr in (start+4, pc+12, first+16)])
    if qemu:
        execute(qemu, "return-multi", 42)
    print("AArch64 returns across literal veneers and aligned continuations passed")


def other_placements(args, caller, resume, audit):
    # An external linker can place the thunk after both contributions
    # or directly at LR. Only the first placement preserves the return.
    Path("return-alt.ld").write_text("""
SECTIONS { . = 0x410000; .text : { *(.text.call) *(.text.resume) } }
""")
    inputs = ["-T", "return-alt.ld", caller, resume, "--defsym=far=0x21000000"]
    for tool, name in [(args.bald, "return-bald"), (args.lld, "return-lld")]:
        if not tool:
            continue
        run(tool, "-static", "-o", name, *inputs)
        image = Path(name).read_bytes()
        syms = symbols(name)
        lr = syms["_start"][0]+8
        if syms["resume"][0] == lr:
            audit(name, inputs)
        else:
            require(target(image, lr-4) == lr, "unexpected return path")
            audit(name, inputs, bad=True)
