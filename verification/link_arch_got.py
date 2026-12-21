"""Static GOT entries, paired instruction users and real PIC inputs."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, compare, damage, execute, reference, reject, signed, word
from link_reference_tools import at, require, run, symbols, symbol_table_header


def got_section(image):
    _, rows = symbol_table_header(image)
    strings = rows[struct.unpack_from("<H", image, 62)[0]]
    start = struct.unpack_from("<Q", image, strings+24)[0]
    for row in rows:
        i = start + struct.unpack_from("<I", image, row)[0]
        if image[i:image.index(0, i)] == b".got":
            flags, addr, offset, size = struct.unpack_from("<4Q", image, row+8)
            require(flags == 2 and addr % 8 == 0 and at(image, addr) == offset, "GOT header")
            return addr, size
    raise AssertionError("missing .got")


def got_target(image, machine, pc):
    high, low = word(image, pc), word(image, pc+4)
    if machine == 183:
        require(high & 0x9f000000 == 0x90000000 and low & 0xffc00000 == 0xf9400000, "ADRP/LDR")
        hi = signed((high >> 5 & 0x7ffff) << 2 | (high >> 29 & 3), 21)
        return (pc & ~4095) + 4096*hi + (low >> 10 & 4095)*8
    require(high & 127 == 0x17 and low & 0x707f == 0x3003, "AUIPC/LD")
    return pc + signed(high & 0xfffff000, 32) + signed(low >> 20, 12)


def static_got(args):
    for target, machine, entry, body, dead in [
        ("aarch64", 183, "bl use\nmov x8,#93\nsvc #0", """
    adrp x3,:got:value
    ldr x3,[x3,:got_lo12:value]
    adrp x4,:got:value
    ldr x4,[x4,:got_lo12:value]
    adrp x5,:got:absent
    ldr x5,[x5,:got_lo12:absent]
    ldr w0,[x3]
    ldr w1,[x4]
    add w0,w0,w1
    add x0,x0,x5
    ret
""", "adrp x6,:got:spare\nldr x6,[x6,:got_lo12:spare]"),
        ("riscv64", 243, "call use\nli a7,93\necall", """
.L1: auipc t0,%got_pcrel_hi(value)
    ld t0,%pcrel_lo(.L1)(t0)
.L2: auipc t1,%got_pcrel_hi(value)
    ld t1,%pcrel_lo(.L2)(t1)
.L3: auipc t2,%got_pcrel_hi(absent)
    ld t2,%pcrel_lo(.L3)(t2)
    lw a0,0(t0)
    lw a1,0(t1)
    add a0,a0,a1
    add a0,a0,t2
    ret
""", ".L4: auipc t3,%got_pcrel_hi(spare)\nld t3,%pcrel_lo(.L4)(t3)"),
    ]:
        qemu = shutil.which("qemu-" + target)
        start = assemble(args.clang, target, "pic-start", ".globl _start\n_start: " + entry)
        use = assemble(args.clang, target, "pic-use", f"""
.globl use
.weak absent
use:
{body}
.section .text.spare,"ax",%progbits
{dead}
""")
        data = assemble(args.clang, target, "pic-provider", """
.globl value, spare
.data
value: .long 21
.section .data.spare,"aw",%progbits
spare: .long 0
""")
        opts = ["--no-relax"]
        for gc in [False, True]:
            inputs = opts + (["--gc-sections"] if gc else []) + [start, use, data]
            path = f"{target}-got-{gc}"
            image, sym = reference(args.ref, path, machine, inputs)
            got, size = got_section(image)
            require(size == (16 if gc else 24) and ("spare" in sym) != gc, "dead GOT use")
            for i, off in enumerate([0, 0, 8]):
                pc = sym["use"] + i*8
                require(got_target(image, machine, pc) == got+off, "incorrect GOT address")
            require(struct.unpack_from("<QQ", image, at(image, got)) == (sym["value"], 0),
                    "incorrect GOT values")
            if not gc:
                require(struct.unpack_from("<Q", image, at(image, got+16))[0] == sym["spare"],
                        "third GOT entry")
            damage(args.ref, inputs, image, sym["use"], sym["use"]+4, got, got+8)
            compare(args, qemu, path, inputs, 42)
            if gc:
                for name, tool in [("ref", args.ref), ("bald", args.bald), ("lld", args.lld)]:
                    if not tool:
                        continue
                    check = path
                    if name != "ref":
                        check = path + "-plain." + name
                        run(tool, "-static", "-o", check, "--no-relax", *inputs[len(opts):])
                    run(args.ref, "--audit", check, *inputs)
                    raw = Path(check).read_bytes()
                    Path("pic-stripped").write_bytes(stripped(raw))
                    run(args.ref, "--audit-stripped", "pic-stripped", *inputs)
                    use_pc = symbols(check)["use"][0]
                    slots = [got_target(raw, machine, use_pc+i) for i in [0, 16]]
                    audit_damage(args.ref, inputs, raw, [at(raw, slot) for slot in slots])

        # Adjacent slots straddle a page, both before the code. Each
        # pair must address the page of its own slot.
        Path("got.ld").write_text("""
SECTIONS {
  . = 0x410ff8;
  .got : { *(.got) }
  . = 0x420000;
  .text : { *(.text*) }
  . = 0x430000;
  .data : { *(.data*) }
}
""")
        inputs = opts + ["--gc-sections", "-T", "got.ld", start, use, data]
        path = target + "-got-pages"
        image, sym = reference(args.ref, path, machine, inputs)
        require(got_section(image) == (0x410ff8, 16) and
                got_target(image, machine, sym["use"]) == 0x410ff8 and
                got_target(image, machine, sym["use"] + 16) == 0x411000, "GOT page carry")
        if qemu:
            execute(qemu, path, 42)

        # The compiler may share one upper relocation between many lows.
        run(args.clang, "--target=" + target + "-linux-gnu", "-fPIC", "-O2", "-ffreestanding",
            "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-x", "c",
            "-c", "-o", "pic.o", "-", source="""
                extern int value;
                int use(void) { return value + 21; }
            """)
        path = target + "-compiler-pic"
        inputs = opts + ["--gc-sections", start, "pic.o", data]
        image, sym = reference(args.ref, path, machine, inputs)
        got, size = got_section(image)
        require(size == 8 and struct.unpack_from("<Q", image, at(image, got))[0] == sym["value"],
                "compiler GOT")
        compare(args, qemu, path, inputs, 42)
        path = target + "-compiler-direct"
        inputs = ["--gc-sections", start, "pic.o", data]
        image, sym = reference(args.ref, path, machine, inputs)
        if machine == 183:
            require(word(image, sym["use"]) == 0xd503201f, "compiler GOT relaxation")
        else:
            # Older Clang only hints the low. Newer Clang hints both
            # instructions and can use a PC-relative ADDI.
            hinted = run("readelf", "-Wr", "pic.o").count("R_RISCV_RELAX") == 2
            low = word(image, sym["use"]+4)
            require(low & 0x707f == (0x13 if hinted else 0x3003), "compiler GOT hints")
        compare(args, qemu, path, inputs, 42)
        for tool, suffix in [(args.bald, ".bald"), (args.lld, ".lld")]:
            if qemu and tool:
                run(args.ref, "--audit", path+suffix, *inputs)

    literals = assemble(args.clang, "aarch64", "got-literal", """
.globl _start, value
_start: ldr x4, .
.reloc _start, R_AARCH64_GOT_LD_PREL19, value
    adrp x5,:got:value
    ldr x6,[x5]
.reloc _start+8, R_AARCH64_LD64_GOTPAGE_LO15, value
    ldr w0,[x4]
    ldr w1,[x6]
    add w0,w0,w1
    mov x8,#93
    svc #0
.data
value: .word 21
""")
    image, sym = reference(args.ref, "a64-got-literal", 183, [literals])
    got, size = got_section(image)
    pc = sym["_start"]
    require(size == 8 and pc + signed(word(image, pc) >> 5 & 0x7ffff, 19)*4 == got and
            got_target(image, 183, pc+4) == got, "GOT literal or GOTPAGE_LO15")
    if qemu_a64 := shutil.which("qemu-aarch64"):
        execute(qemu_a64, "a64-got-literal", 42)

    malformed = assemble(args.clang, "aarch64", "bad-got", """.globl _start
_start: nop
.reloc _start, R_AARCH64_LD64_GOT_LO12_NC, _start
""")
    reject(args.ref, "expected 64-bit GOT load", malformed)
    bad_rv = assemble(args.clang, "riscv64", "bad-rv-got", """.globl _start
_start: .word 0
.reloc _start, R_RISCV_GOT_HI20, _start
""")
    reject(args.ref, "expected AUIPC", bad_rv)
    bad_addend = assemble(args.clang, "riscv64", "got-addend", """.globl _start
_start: auipc t0,0
.reloc _start, R_RISCV_GOT_HI20, _start+4
""")
    reject(args.ref, "unexpected GOT addend", bad_addend)
    print("Static GOT sharing, GC, weak references and compiler PIC passed")
