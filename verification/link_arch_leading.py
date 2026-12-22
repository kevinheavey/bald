"""Exercise AArch64 test-bit branches at both ends of a long contribution."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_islands import via
from link_arch_tools import assemble, damage, execute, reference, reject, signed, word
from link_arch_veneers import target
from link_reference_tools import at, require, run


def script(address):
    Path("leading.ld").write_text(f"""
SECTIONS {{
    . = 0x410000;
    .text : {{ *(.text) }}
    span = SIZEOF(.text);
    . = {address};
    .finish : {{ *(.finish) }}
}}
""")


def destination(args):
    return assemble(args.clang, "aarch64", "leading-finish", """
.section .finish,"ax",%progbits
.globl finish
.type finish,%function
finish:
    mov w8,#93
    svc #0
""")


def leading(args):
    def obj(name, insns):
        return assemble(args.clang, "aarch64", "leading-" + name, insns)

    # No terminator before the long caller. Sequential execution must
    # skip the whole leading reservation and still enter the original code.
    fall = obj("fall", """
.globl _start
_start:
    mov w16,#42
    adr x9,site
    .rept 6
    nop
    .endr
""")
    large = obj("large", """
.text
.p2align 5
.globl site,second,stop,late
.type site,%function
site:
    mov w0,w16
    tbz w0,#1,finish
second:
    tbnz w0,#1,finish
    brk #0
stop:
.size site,.-site
    .space 32768
late:
    tbz w0,#1,finish
""")
    dest = destination(args)

    for far in [False, True]:
        name = f"leading-{far}"
        address = 0x10000000 if far else 0x800000
        script(address)
        files = ["-T", "leading.ld", "--gc-sections", fall, large, dest]
        inputs = ["--extend-branches", *files]
        reject(args.ref, "distant AArch64", *files)
        raw, labels = reference(args.ref, name, 183, inputs)
        Path("leading-stripped").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "leading-stripped", *inputs)
        pc, late = labels["site"], labels["late"]
        require(pc == labels["_start"]+64 and pc % 32 == 0 and labels["second"] == pc+8 and
                labels["stop"] == pc+16 and late == pc+32784, "moved code or labels")
        require(labels["finish"] == address and target(raw, pc-32) == pc, "leading guard")
        first, last = via(raw, pc+4, 14), via(raw, late, 14)
        require(via(raw, pc+8, 14) == first and first < pc and last > late, "island sharing")
        if far:
            for loc in [first, last]:
                require(struct.unpack_from("<IIQ", raw, at(raw, loc)) ==
                        (0x58000050, 0xd61f0200, address), "wrong IP0 body")
        else:
            require(target(raw, first) == target(raw, last) == address, "wrong B body")
        require(labels["span"] == last + (16 if far else 4) - labels["_start"], "script extent")
        if qemu := shutil.which("qemu-aarch64"):
            execute(qemu, name, 42)
        addresses = [pc-32, pc-(24 if far else 8), first, pc+4, pc+8, pc+1234, late, last]
        damage(args.ref, inputs, raw, *addresses)
        audit_damage(args.ref, inputs, raw, [at(raw, a) for a in addresses])
    # The first body just fits. The next one would start 32768
    # bytes after the last test-bit branch, one instruction too far.
    tight = obj("tight", """
.globl _start
_start:
    mov w0,#42
    cbz w0,trap
    tbz w0,#1,trap
    tbnz w0,#1,finish
    .space 32752
""")
    trap = obj("trap", """
.section .finish,"ax",%progbits
.globl trap
trap:
    brk #0
""")
    script(0x800000)
    options = ["--extend-branches", "--no-relax", "-T", "leading.ld"]
    inputs = [*options, tight, trap, dest]
    raw, labels = reference(args.ref, "leading-tight", 183, inputs)
    pc = labels["_start"]
    require(via(raw, pc+4, 19) == via(raw, pc+8, 14) == pc+32772, "missed last reachable slot")
    require(target(raw, pc+32772) == labels["trap"], "wrong shared tail")
    first = via(raw, pc+12, 14)
    require(first < pc and target(raw, first) == labels["finish"], "wrong leading destination")
    Path("leading-stripped").write_bytes(stripped(raw))
    run(args.ref, "--audit-stripped", "leading-stripped", *inputs)
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, "leading-tight", 42)

    # Both TSTBR14s reach the most negative signed displacement.
    # The second site must get the closer body, even in input order.
    boundary = obj("boundary", """
    .space 32752
.globl _start
_start:
    mov w0,#42
    tbz w0,#1,trap
    nop
    tbnz w0,#1,finish
    .space 32768
""")
    inputs = [*options, boundary, trap, dest]
    raw, labels = reference(args.ref, "leading-boundary", 183, inputs)
    for delta, name in [(4, "trap"), (12, "finish")]:
        pc = labels["_start"]+delta
        first = via(raw, pc, 14)
        require(pc-first == 32768 and target(raw, first) == labels[name], "leading signed edge")
    Path("leading-stripped").write_bytes(stripped(raw))
    run(args.ref, "--audit-stripped", "leading-stripped", *inputs)
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, "leading-boundary", 42)

    print("AArch64 shared leading and trailing islands, fallthrough and long input bytes passed")


def detours(args):
    dest = destination(args)
    options = ["--extend-branches", "--no-relax", "-T", "leading.ld"]
    script(0x800000)
    middle = assemble(args.clang, "aarch64", "leading-middle", """
    .space 32768
.globl _start,site,second
_start:
    mov w0,#42
    cmp w0,#42
    adr x11,.Lend
site:
    tbz w0,#1,finish
    b.ne .Lend
    adr x12,.Lend
    cmp x11,x12
    b.ne .Lend
second:
    tbnz w0,#1,finish
.Lend:
    brk #0
    .space 32768
""")
    reject(args.ref, "distant AArch64", *options[1:], middle, dest)
    for far, address in [(False, 0x800000), (True, 0x10000000)]:
        script(address)
        name = f"leading-middle-{far}"
        inputs = [*options, middle, dest]
        raw, labels = reference(args.ref, name, 183, inputs)
        Path("middle-bare").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "middle-bare", *inputs)
        damage_at = []
        for key, op in [("site", 0x36080000), ("second", 0x37080000)]:
            pc = labels[key]
            test = target(raw, pc)
            body = via(raw, test, 14)
            require(pc-test > 32768 and word(raw, pc) >> 26 == 5, "dispatch B")
            require(word(raw, test) & ~0x7ffe0 == op, "lost test opcode, bit or register")
            require(word(raw, test+4) >> 26 == 5 and target(raw, test+4) == pc+4, "return B")
            if far:
                require(struct.unpack_from("<IIQ", raw, at(raw, body)) ==
                        (0x58000050, 0xd61f0200, address), "middle literal")
            else:
                require(target(raw, body) == address, "middle B")
            damage_at.extend([pc, test, test+4, body, body-(8 if far else 4)])
        audit_damage(args.ref, inputs, raw, [at(raw, a) for a in damage_at])
        if qemu := shutil.which("qemu-aarch64"):
            execute(qemu, name, 42)
    # No raw edge crosses either test. A local reservation is smaller
    # than the two-way dispatcher and needs no B to a section boundary.
    safe = assemble(args.clang, "aarch64", "leading-private", """
    .space 32768
.globl _start,site,second
_start:
    mov w0,#42
site:
    tbz w0,#1,finish
second:
    tbnz w0,#1,finish
    brk #0
    .space 32768
""")
    script(0x10000000)
    inputs = [*options, safe, dest]
    raw, labels = reference(args.ref, "leading-private", 183, inputs)
    Path("private-stripped").write_bytes(stripped(raw))
    run(args.ref, "--audit-stripped", "private-stripped", *inputs)
    for label in ("site", "second"):
        pc = labels[label]
        body = pc + signed(word(raw, pc) >> 5 & 0x3fff, 14)*4
        require(target(raw, pc-32) == pc and body == pc//8*8-16,
                "interior guard or conditional target")
        require(struct.unpack_from("<IIQ", raw, at(raw, body)) ==
                (0x58000050, 0xd61f0200, 0x10000000), "interior absolute target")
        audit_damage(args.ref, inputs, raw, [at(raw, x) for x in (pc-32, pc, body, body+8)])
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, "leading-private", 42)
    # The ADR crosses the test. Keep it with its target by placing
    # the guard before the packed word containing the ADR and NOP.
    for op in ["tbz", "tbnz"]:
        obj = assemble(args.clang, "aarch64", "leading-cross-" + op, f"""
    .space 32768
.globl _start,marker,site
_start:
    mov w0,#42
    mov w8,#93
marker:
    nop
    adr x10,.Lnext
site:
    {op} w0,#1,finish
    nop
.Lnext:
    adr x11,.Lnext
    cmp x10,x11
    b.ne .Lbad
    svc #0
.Lbad:
    brk #0
    .space 32768
""")
        inputs = [*options, obj, dest]
        name = "leading-cross-" + op
        raw, labels = reference(args.ref, name, 183, inputs)
        mark, pc = labels["marker"], labels["site"]
        require(mark == labels["_start"]+40 and pc == mark+8 and
                target(raw, mark-32) == mark and via(raw, pc, 14) == mark-16,
                "missed earlier AArch64 cut")
        require(word(raw, mark+4) == 0x1000006a, "changed raw ADR")
        Path("cross-stripped").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "cross-stripped", *inputs)
        audit_damage(args.ref, inputs, raw, [at(raw, a) for a in (mark-32, mark-16, mark+4, pc)])
        if qemu := shutil.which("qemu-aarch64"):
            execute(qemu, name, 42)
    print("AArch64 interior tests, conditional returns and long transfers passed")


def aligned_fallthrough(args):
    """A newly aligned caller must not expose a zero word before its first instruction."""
    def obj(name, code):
        return assemble(args.clang, "aarch64", "aligned-" + name, code)

    before = obj("before", """
.globl _start
_start:
    mov w0,#42
""")
    finish = obj("finish", """
.section .finish,"ax",%progbits
.globl finish
.type finish,%function
finish:
    mov w8,#93
    svc #0
""")
    for large in [False, True]:
        caller = obj(str(large), f"""
.text
.p2align 2
.globl site
site:
    tbz w0,#1,finish
    tbnz w0,#1,finish
    brk #0
    .space {32768 if large else 0}
""")
        for far in [False, True]:
            name = f"aligned-{large}-{far}"
            script(0x10000000 if far else 0x800000)
            inputs = ["--extend-branches", "-T", "leading.ld", before, caller, finish]
            raw, labels = reference(args.ref, name, 183, inputs)
            Path("aligned-stripped").write_bytes(stripped(raw))
            run(args.ref, "--audit-stripped", "aligned-stripped", *inputs)
            gap = labels["_start"]+4
            if large or far:
                require(labels["site"] == gap+4+(32 if large else 0), "incorrectly aligned caller")
                require(word(raw, gap) == 0xd503201f, "fallthrough would execute zero padding")
                damage(args.ref, inputs, raw, gap)
                audit_damage(args.ref, inputs, raw, [at(raw, gap)])
            else:
                require(labels["site"] == gap, "unnecessary fallthrough padding")
            if qemu := shutil.which("qemu-aarch64"):
                execute(qemu, name, 42)
    print("AArch64 alignment fallthrough into guarded leading and trailing transfers passed")
