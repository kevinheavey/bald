"""Exercise guarded branches, full-width targets and ELFv2 TOC transitions."""

from link_arch_audit import audit_damage
from link_arch_tools import distant, reject, signed, word
from link_reference_tools import at, require


def loong_stubs(args, obj, check):
    caller = obj("stub-source", """
.globl _start
_start:
  addi.d $a0, $zero, 0
  bnez $a0, far
  bl far
  addi.d $a7, $zero, 93
  syscall 0
""")
    target = obj("stub-target", """
.globl far
.type far, %function
far:
  addi.d $a0, $zero, 42
  jr $ra
""")
    for bits in (24, 33):
        opts = ["--extend-branches", caller, distant(target, 1 << bits)]
        image, s = check("stub-" + str(bits), opts, external=False)
        pc = s["_start"] + 4
        w = word(image, pc)
        stub = pc + signed((w & 31) << 16 | (w >> 10 & 65535), 21)*4
        require(stub == s["_start"] + 24, "B21 must reach the guarded body")
        require(word(image, stub) >> 26 == (20 if bits == 24 else 5), "LoongArch stub form")
        audit_damage(args.ref, opts, image, [at(image, x) for x in (pc, stub-4, stub)])
        if bits == 33:
            audit_damage(args.ref, opts, image, [at(image, stub+i) for i in (4, 8, 12, 16, 20, 36)])

    large = obj("large", """
.globl _start,site
.p2align 5
_start:
  addi.d $a0, $zero, 42
site:
  bne $a0, $zero, exit
  break 1
  .space 131072
""")
    end = obj("exit", """
.globl exit
exit:
  addi.d $a7, $zero, 93
  syscall 0
""")
    opts = ["--extend-branches", large, end]
    image, s = check("leading", opts, external=False)
    pc = s["site"]
    stub = pc + 4*signed(word(image, pc) >> 10 & 65535, 16)
    require(stub == s["_start"]-28 and s["_start"] % 32 == 0 and
            word(image, stub-4) == 0x50002000, "aligned leading B16 island")
    audit_damage(args.ref, opts, image, [at(image, x) for x in (stub-4, stub, pc)])


def power_stubs(args, obj, check, modern, plain, caller, callee):
    opts = ["--extend-branches", modern, plain]
    image, s = check("notoc-stub", opts, external=False)
    pc = s["_start"]
    stub = pc + signed(word(image, pc) & 0x3fffffc, 26)
    require(word(image, stub+24) == 0x4e800420, "NOTOC must enter via r12 and bctr")
    audit_damage(args.ref, opts, image, [at(image, stub+i) for i in range(-4, 28, 4)])
    distant_call = obj("long-call", """
.globl _start
_start:
  bl remote
  li 0,1
  sc
""")
    remote = obj("remote", """
.globl remote
.type remote,@function
remote:
  li 3,42
  blr
""")
    opts = ["--extend-branches", distant_call, distant(remote, 1 << 33)]
    image, s = check("long-call", opts, external=False)
    pc = s["_start"]
    stub = pc + signed(word(image, pc) & 0x3fffffc, 26)
    require(word(image, pc) & 1 and word(image, stub+4) & 65535 == s["remote"] >> 32,
            "PowerPC long call must preserve LK and the high address")
    audit_damage(args.ref, opts, image, [at(image, stub+i) for i in (4, 8, 24)])
    opts = ["--extend-branches", caller, distant(callee, 1 << 24)]
    image, s = check("conditional-stub", opts, external=False)
    pc = s["_start"] + 8
    stub = pc + signed(word(image, pc) & 0xfffc, 16)
    require(stub + signed(word(image, stub) & 0x3fffffc, 26) == s["enter"], "REL14 to REL24")
    large = obj("large", """
.globl _start,finish,last
.p2align 4
_start:
  li 3,0
  cmpdi 3,0
  beq enter
  trap
finish:
  li 0,1
  sc
  .space 32768
last:
  beq enter
  trap
""")
    opts = ["--extend-branches", large, distant(callee, 1 << 24)]
    image, s = check("leading", opts, external=False)
    pc = s["_start"] + 8
    stub = pc + signed(word(image, pc) & 0xfffc, 16)
    require(stub == s["_start"]-12 and word(image, stub-4) == 0x48000010,
            "aligned leading REL14 island")
    audit_damage(args.ref, opts, image, [at(image, x) for x in (stub-4, stub, pc)])
    last = s["last"]
    tail = last + signed(word(image, last) & 0xfffc, 16)
    require(tail > last and tail + signed(word(image, tail) & 0x3fffffc, 26) == s["enter"],
            "keep the rear REL14 island")
    audit_damage(args.ref, opts, image, [at(image, x) for x in (tail, last)])
    target = obj("clobber", """
.globl overwrite
.type overwrite, @function
overwrite:
.localentry overwrite, 1
  li 2, 0
  blr
""")
    source = """
.globl _start
_start:
  stdu 1,-64(1)
  li 2,42
  bl overwrite
  nop
  mr 3,2
  li 0,1
  sc
"""
    opts = ["--extend-branches", obj("restore", source), target]
    image, s = check("restore", opts, external=False)
    pc = s["_start"] + 8
    stub = pc + signed(word(image, pc) & 0x3fffffc, 26)
    require(word(image, stub) == 0xf8410018 and word(image, pc+4) == 0xe8410018,
            "save and restore the caller TOC")
    audit_damage(args.ref, opts, image, [at(image, x) for x in (pc, pc+4, stub, stub+28)])
    reject(args.ref, "restore NOP", "--extend-branches",
           obj("no-nop", source.replace("nop", "li 3,0")), target)
