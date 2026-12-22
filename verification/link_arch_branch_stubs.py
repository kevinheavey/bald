"""Exercise guarded branches, full-width targets and ELFv2 TOC transitions."""

from link_arch_audit import audit_damage
from link_arch_tools import distant, reject, signed, word
from link_reference_tools import at, require


def loong_stubs(args, obj, check):
    interior_stubs(args, obj, check, power=False)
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
    interior_stubs(args, obj, check, power=True)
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
    restore_entries(args, obj, check, target)


def restore_entries(args, obj, check, target):
    # The assembler resolves numeric labels without retaining any
    # corresponding symbol or relocation. An extra path to the NOP
    # would restore r2 from a slot the caller never populated.
    code = """
.globl _start
.type _start, @function
_start:
  addis 2, 12, .TOC.-_start@ha
  addi 2, 2, .TOC.-_start@l
.localentry _start, .-_start
  stdu 1,-64(1)
  li 2,0
  std 2,24(1)
  li 2,42
  b 1f
  bl overwrite
1:
  nop
2:
  mr 3,2
  li 0,1
  sc
"""
    # The relocated branch skips the eight-byte global entry. Its
    # addend alone points at the branch itself.
    relocated = ".reloc ., R_PPC64_REL24, _start+24\n  .long 0x48000000"
    half = ".reloc ., R_PPC64_ADDR16_LO, _start\n  .long 0x48000000"
    for name, body in [
        ("forward", code),
        ("conditional", code.replace("b 1f", "beq 1f")),
        ("backward", code.replace("b 1f", "nop") + "  bne 1b\n"),
        ("link", code.replace("b 1f", "bl 1f")),
        ("relocated", code.replace("b 1f", relocated)),
        ("partial-branch", code.replace("b 1f", half)),
        ("absolute", code.replace("b 1f", "ba 4")),
        ("local-entry", code.replace("b 1f", """.globl alternate
.type alternate, @function
alternate:
.localentry alternate, 4""")),
    ]:
        reject(args.ref, "unsafe PowerPC TOC restore", "--extend-branches",
               obj("restore-" + name, body), target)

    # Skipping both words is safe. Exercise the return path as well.
    for name, jump in [("skip", "b 2f"), ("call", "nop"),
                       ("skip-relocated", relocated.replace("+24", "+28"))]:
        opts = ["--extend-branches", obj("restore-" + name, code.replace("b 1f", jump)), target]
        image, syms = check("restore-" + name, opts, external=False)
        require(word(image, syms["_start"]+32) == 0xe8410018, "missing TOC restore")


def interior_stubs(args, obj, check, *, power):
    # Both boundaries miss both tests. Fall through the first guard
    # and the untaken test, then take the second transfer.
    side = 32768 if power else 131072
    setup = "li 3,42\n  cmpdi 3,42" if power else "addi.d $a0,$zero,42"
    tests = ("bne stop", "beq stop", "trap") if power else (
        "beq $a0,$zero,stop", "bne $a0,$zero,stop", "break 1")
    source = f"""
.globl _start,first,site
.p2align 5
.space {side}
_start:
  {setup}
first:
  {tests[0]}
site:
  {tests[1]}
  {tests[2]}
  .space {side}
"""
    if power:
        # This third test needs a leading stub in the same input.
        source = source.replace(".space 32768", ".globl edge\nedge: beq stop\n.space 32764", 1)
    caller = obj("middle", source)
    stop = obj("stop", """
.globl stop
.type stop,@function
stop:
  li 0,1
  sc
""" if power else """
.globl stop
.type stop,%function
stop:
  addi.d $a7,$zero,93
  syscall 0
""")
    for far in (False, True):
        target = distant(stop, 1 << 33) if far else stop
        opts = ["--extend-branches", caller, target]
        image, labels = check(f"middle-{far}", opts, external=False)
        require(labels["site"] == labels["first"]+36, "overlapping interior stubs")
        if power:
            pc = labels["edge"]
            require(signed(word(image, pc) & 0xfffc, 16) == -28 and
                    word(image, pc-32) == 0x48000020, "lost leading stub during interior placement")
        for label in ("first", "site"):
            pc = labels[label]
            encoded = word(image, pc)
            delta = signed(encoded & 0xfffc, 16) if power else 4*signed(encoded >> 10 & 65535, 16)
            stub = pc+delta
            require(delta == -28 and word(image, stub-4) == (0x48000020 if power else 0x50002000),
                    "misplaced guard or interior branch")
            body = word(image, stub)
            if far:
                offset, op = (24, 0x4e800420) if power else (16, 0x4c000280)
                require(word(image, stub+offset) == op, "missing non-linking long transfer")
            else:
                hop = signed(body & 0x3fffffc, 26) if power else 4*signed(
                    (body & 1023) << 16 | body >> 10 & 65535, 26)
                require(stub+hop == labels["stop"], "bad register-preserving interior hop")
        damaged = [labels["first"]-32] if not far else [labels["first"], labels["site"]-28]
        audit_damage(args.ref, opts, image, [at(image, pc) for pc in damaged])

    # An unrelocated branch jumps across both tests to the trap.
    # Neither cut can preserve its displacement.
    raw = ".long 0x4800000c" if power else ".word 0x50000c00"
    unsafe = obj("crossed", source.replace("first:", raw + "\nfirst:"))
    reject(args.ref, "distant", "--extend-branches", unsafe, stop)
    if power:
        entry = source.replace("_start:", ".type _start,@function\n_start:\n.localentry _start,8")
        reject(args.ref, "distant", "--extend-branches", obj("entry-cut", entry), stop)
