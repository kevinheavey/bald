"""ELFv2 local calls, TOC setup, Power10 prefixed instructions and data."""

from pathlib import Path
import struct

from link_arch_audit import audit_damage, symbol_row
from link_arch_branch_stubs import power_stubs
from link_arch_cross import program, rust_worker, section, worker
from link_arch_tools import assemble, distant, reject, signed, word
from link_reference_tools import at, require, run


def powerpc64le(args):
    target = "powerpc64le"
    if "ppc64le" not in run(args.clang, "--print-targets"):
        print("Skipping PowerPC64LE without a capable Clang")
        return

    def obj(name, source):
        return assemble(args.clang, target, "ppc-" + name, ".abiversion 2\n" + source)

    def check(name, inputs, **kwargs):
        image, syms = program(args, "ppc64le", 21, "ppc-" + name, inputs, **kwargs)
        require(struct.unpack_from("<I", image, 48)[0] == 2, "expected ELFv2")
        return image, syms

    add = """
.globl add
.type add, @function
add:
  addi 3, 3, 2
  blr
"""
    start = obj("start", """
.globl _start, pointer
.type _start, @function
_start:
  addis 2, 12, .TOC.-_start@ha
  addi 2, 2, .TOC.-_start@l
.localentry _start, .-_start
  bl worker
  nop
  li 0, 1
  sc
pointer:
  .quad worker
""" + add)
    rust_worker(target, start, check)
    plain = worker(args.clang, target, False)
    pic = worker(args.clang, target, False, pic=True)
    for name, flags, code, frame in [
        ("plain", [], plain, False),
        ("frame", ["--gc-sections"], worker(args.clang, target, True), True),
        ("pic", ["--relax"], pic, False),
        ("fixed", ["--no-relax"], pic, False),
        ("small", [], worker(args.clang, target, False, pic=True, model="small"), False),
        ("large", [], worker(args.clang, target, False, pic=True, model="large"), False),
    ]:
        opts = [*flags, start, code]
        image, syms = check(name, opts, frame=frame)
        entry = syms["_start"]
        pc = entry+8
        w = word(image, pc)
        require(w >> 26 == 18 and w & 3 == 1 and
                pc + signed(w & 0x3fffffc, 26) == syms["worker"]+8, "wrong local entry")
        require(struct.unpack_from("<Q", image, at(image, syms["pointer"]))[0] == syms["worker"],
                "function pointer must use global entry")
        for label in [b"worker", b"_start"]:
            require(image[symbol_row(image, label)+5] == 0x60, "missing local-entry bits")
        origin = syms[".TOC."]
        require(struct.unpack_from("<Q", image, at(image, origin-32768))[0] == origin,
                "PowerPC64 TOC origin")
        require(entry + signed(word(image, entry) & 65535, 16)*65536 +
                signed(word(image, entry+4) & 65535, 16) == origin, "bad TOC setup")
        if not frame:
            audit_damage(args.ref, opts, image, [48, *(at(image, addr) for addr in
                         [entry, entry+4, pc, syms["worker"]+8, syms["pointer"], origin-32768])])
        bad = bytearray(image)
        bad[symbol_row(bad, b"worker")+5] ^= 0x20
        Path("ppc-wrong-entry").write_bytes(bad)
        for mode in ["--check", "--audit"]:
            run(args.ref, mode, "ppc-wrong-entry", *opts, failure="uncaught exception")

    # A Power10 caller with no TOC can call another PC-relative function.
    modern = obj("notoc", """
.globl _start
.type _start, @function
_start:
  bl worker@notoc
  li 0, 1
  sc
""" + add)
    code = worker(args.clang, target, False, cpu="pwr10")
    image, syms = check("power10", [modern, code], cpu="power10")
    raw = Path(code).read_bytes()
    pc = syms["worker"] + struct.unpack_from("<Q", raw, section(raw, ".rela.text"))[0]
    hi, lo = word(image, pc), word(image, pc+4)
    require(hi >> 26 == 1 and pc + signed((hi & 0x3ffff) << 16 | lo & 0xffff, 34)
            == syms["answer"], "bad PCREL34")
    audit_damage(args.ref, [modern, code], image, [at(image, pc), at(image, pc+4)])
    reject(args.ref, "TOC interworking", modern, plain)

    caller = obj("branches", """
.globl _start, finish, pointer
_start:
  li 3, 0
  cmpdi 3, 0
  beq enter
  trap
finish:
  li 0, 1
  sc
pointer:
  .quad enter
  .long enter - .
  .quad enter - .
""")
    callee = obj("back", """
.globl enter
enter:
  li 3, 42
  b finish
""")
    image, syms = check("back", [caller, callee])
    at_ptr = syms["pointer"]
    a, b, c = struct.unpack_from("<Qiq", image, at(image, at_ptr))
    require(a == b+at_ptr+8 == c+at_ptr+12 == syms["enter"], "PowerPC pointers")
    audit_damage(args.ref, [caller, callee], image,
                 [at(image, a) for a in [syms["_start"]+8, syms["enter"]+4, at_ptr+12]])
    reject(args.ref, "distant PowerPC branch", caller, distant(callee, 1 << 24))
    power_stubs(args, obj, check, modern, plain, caller, callee)
    raw = bytearray(Path(start).read_bytes())
    raw[section(raw)+8] |= 2  # AA changes a relative branch to absolute.
    Path("ppc-bad-branch.o").write_bytes(raw)
    reject(args.ref, "relative PowerPC branch", "ppc-bad-branch.o", plain)
    raw = bytearray(Path(plain).read_bytes())
    raw[symbol_row(raw, b"worker")+5] = 0xe0
    Path("ppc-bad-entry.o").write_bytes(raw)
    reject(args.ref, "invalid PowerPC local entry", start, "ppc-bad-entry.o")
    raw = bytearray(Path(start).read_bytes())
    raw[48] = 1
    Path("ppc-v1.o").write_bytes(raw)
    reject(args.ref, "unsupported ELF flags", "ppc-v1.o", plain)
    print("PowerPC64LE ELFv2 local and global entries, TOC, C frames and Power10 passed")
