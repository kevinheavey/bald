"""Guarded AArch64 conditional branches across distant contributions."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, damage, distant, execute, reference, reject, signed, word
from link_arch_veneers import target
from link_reference_tools import at, require, run


def via(image, pc, bits):
    return pc + 4*signed((word(image, pc) >> 5) & ((1 << bits)-1), bits)


def islands(args):
    def obj(name, code):
        return assemble(args.clang, "aarch64", "island-" + name, code)

    def link(name, *objects):
        inputs = ["--extend-branches", *objects]
        image, labels = reference(args.ref, "island-" + name, 183, inputs)
        Path("island-stripped").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "island-stripped", *inputs)
        return inputs, image, labels

    def check(name, inputs, image, addresses):
        damage(args.ref, inputs, image, *addresses)
        audit_damage(args.ref, inputs, image, [at(image, a) for a in addresses])
        if qemu := shutil.which("qemu-aarch64"):
            execute(qemu, "island-" + name, 42)

    # The taken edge must preserve both IP0 and the condition flags.
    # All five branches share one B, even across the two field widths.
    caller = obj("caller", """
.globl _start
_start:
    mov x16,#42
    cmp x16,#42
    cbz x16,done
    b.ne done
    tbnz x16,#63,done
    tbz x16,#1,done
    cbnz w16,done
    brk #0
""")
    done = obj("done", """
.globl done
done:
    csel w0,w16,wzr,eq
    mov w8,#93
    svc #0
""")
    for name, parts in [("forward", [caller, distant(done, 1 << 23)]),
                        ("back", [done, distant(caller, 1 << 23)])]:
        reject(args.ref, "distant AArch64", *parts)
        inputs, image, labels = link(name, *parts)
        pc = labels["_start"]
        jump = pc+36
        require(word(image, pc+32) == 0x14000002 and target(image, jump) == labels["done"],
                "bad guarded island")
        for i, (width, original) in enumerate([(19, 0xb4000010), (19, 0x54000001),
                (14, 0xb7f80010), (14, 0x36080010), (19, 0x35000010)]):
            site = pc+8+4*i
            require(via(image, site, width) == jump and
                    word(image, site) & ~(((1 << width)-1) << 5) == original, "changed condition")
        check(name, inputs, image, [pc+8, pc+12, pc+16, pc+20, pc+24, pc+32, jump])
        run(args.ref, "--audit", "island-"+name, *parts, failure="uncaught exception")

    # With no terminator in the caller, sequential execution must pass
    # over both islands, including the IP0 veneer and its literal.
    end = obj("end", """
.globl _start
_start:
    mov x0,#42
    tbnz x0,#0,fail
    cbz x0,far
""")
    cont = obj("cont", ".globl cont\ncont: mov x8,#93\nsvc #0")
    fail = obj("fail", ".globl fail\nfail: brk #0\n.quad cont")
    far = obj("far", ".globl far\n.type far,%function\nfar: brk #1")
    Path("islands.ld").write_text("""
SECTIONS {
  . = 0x410000;
  .text : { *(.text) }
  span = SIZEOF(.text);
}
""")
    inputs, image, labels = link("skip", "--no-relax", end, cont, distant(fail, 1 << 23),
                                 distant(far, 1 << 28))
    pc = labels["_start"]
    hop = via(image, pc+4, 14)
    ip = via(image, pc+8, 19)
    require(hop == pc+16 and ip == pc+24 and target(image, pc+12) == pc+20 and
            target(image, pc+20) == ip+16 == labels["cont"], "unsafe fallthrough")
    require(target(image, hop) == labels["fail"] and
            struct.unpack_from("<IIQ", image, at(image, ip)) ==
            (0x58000050, 0xd61f0200, labels["far"]), "wrong long branch target")
    check("skip", inputs, image, [pc+12, hop, pc+20, ip, ip+4, ip+8])
    # The same tail jumps farther than a B can reach. Execute the
    # literal veneer, including the four bytes of alignment padding.
    taken = obj("taken", ".globl _start\n_start: mov w0,#42\ncbnz w0,exit")
    finish = obj("exit", ".globl exit\n.type exit,%function\nexit: mov x8,#93\nsvc #0")
    inputs, image, labels = link("taken", taken, distant(finish, 1 << 28))
    pc = labels["_start"]
    require(via(image, pc+4, 19) == pc+16 and target(image, pc+8) == pc+32, "IP0 guard")
    check("taken", inputs, image, [pc+4, pc+8, pc+16, pc+20, pc+24])

    # The script measures the guarded pair, even with an absolute target.
    jump = obj("jump", ".globl _start\n_start: b.eq outside")
    inputs, image, labels = link("script", "-T", "islands.ld", jump, "--defsym=outside=0x840000")
    require(labels["span"] == 12, "script omitted guarded island")
    audit_damage(args.ref, inputs, image, [at(image, labels["_start"]+4)])
    reject(args.ref, "unaligned", "--extend-branches", jump, "--defsym=outside=0x840001")
    reject(args.ref, "cannot clobber IP0", "--extend-branches", jump, "--defsym=outside=0x21000000")
    weak = obj("weak", ".weak missing\n.globl _start\n_start: cbz w0,missing")
    reject(args.ref, "unresolved weak branch", "--extend-branches", weak)
    # The first branch-only body starts exactly 128 MiB from finish.
    # Growing the preceding contribution displaces it, and promoting
    # that body in turn displaces the one targeting also. Only spare
    # remains reachable via B. Both finish users must still share.
    cascade = obj("cascade", """
.globl _start
_start:
    mov w0,#42
    tbz w0,#1,finish
    tbnz w0,#1,finish
    cbz w0,also
    cbz w0,spare
""")
    head = obj("head", """
.section .head,"ax",%progbits
.globl head
head: b outside
""")
    back = """
.section .back,"ax",%progbits
.globl finish,also,spare
.type finish,%function
.type also,%function
.space 28
finish: mov w8,#93
    svc #0
.space 20
also: brk #0
.space 196
spare: brk #1
"""
    Path("grow.ld").write_text("""
SECTIONS {
  . = 0x1000000;
  .back : { *(.back) }
  . = 0x9000000;
  .text : { *(.head) *(.text) }
  span = SIZEOF(.text);
}
""")
    flags = ["-T", "grow.ld", "--defsym=outside=0x20000000", cascade, head]
    dest = obj("back", back)
    for flag in ["--relax", "--no-relax"]:
        name = "cascade" + flag
        inputs, image, labels = link(name, flag, *flags, dest)
        pc = labels["_start"]
        require(labels["span"] == 96 and pc == 0x9000018, "wrong placement after promotion")
        require(via(image, pc+4, 14) == via(image, pc+8, 14) == pc+24 and
                via(image, pc+12, 19) == pc+48 and via(image, pc+16, 19) == pc+68 and
                target(image, pc+68) == labels["spare"], "bad promotion or sharing")
        for offset, symbol in [(24, "finish"), (48, "also")]:
            require(struct.unpack_from("<IIQ", image, at(image, pc+offset)) ==
                    (0x58000050, 0xd61f0200, labels[symbol]), "wrong promoted target")
        check(name, inputs, image, [pc+i for i in [4, 8, 20, 32, 40, 56, 64, 68]])
    bad = obj("local", back.replace(".type also,%function", ""))
    reject(args.ref, "cannot clobber IP0", "--extend-branches", *flags, bad)

    print("Guarded AArch64 test, compare and conditional branch islands passed")
