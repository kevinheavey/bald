"""RV64 optional functions, weak control flow and exact instruction audits."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, execute, reference, reject, word
from link_reference_tools import at, require, run, symbols


GUARD_START = """
.globl _start
_start:
    call answer
    li a7,93
    ecall
"""

GUARD = """
extern int optional(void) __attribute__((weak));
int answer(void) { return optional ? optional() : 42; }
"""

PRESENT = "int optional(void) { return 37; }\n"


def weak_calls(args):
    qemu = shutil.which("qemu-riscv64")
    flags = ["-march=rv64im", "-mabi=lp64"]
    start = assemble(args.clang, "riscv64", "weak-start", GUARD_START, *flags)
    clang = [args.clang, "--target=riscv64-linux-gnu"]
    gcc = shutil.which("riscv64-linux-gnu-gcc") or shutil.which("riscv64-linux-gnu-gcc-14")
    builds = [("pic", clang, ["-fPIC"]), ("low", clang, ["-fno-pic", "-mcmodel=medlow"])]
    if gcc:
        builds.append(("gnu", [gcc], ["-fno-pic", "-mcmodel=medlow"]))
    for model, compiler, mode in builds:
        run(*compiler, *flags, *mode, "-O2", "-ffreestanding",
            "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
            "-c", "-x", "c", "-o", model+".o", "-", source=GUARD)
    run(*clang, *flags, "-O2", "-ffreestanding", "-fPIC", "-fno-asynchronous-unwind-tables",
        "-fno-unwind-tables", "-c", "-x", "c", "-o", "present.o", "-",
        source=PRESENT)

    def audit(path, inputs, expected):
        if qemu:
            execute(qemu, path, expected)
        run(args.ref, "--audit", path, *inputs)
        image = Path(path).read_bytes()
        Path("bare").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "bare", *inputs)
        return image

    for policy in ["--relax", "--no-relax"]:
        for model, _, _ in builds:
            for more, expected in [([], 42), (["present.o"], 37)]:
                inputs = [policy, "--gc-sections", start, model+".o", *more]
                name = f"weak-{model}-{expected}{policy}"
                reference(args.ref, name, 243, inputs)
                audit(name, inputs, expected)
                for tool in [args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
                    if tool:
                        run(tool, "-static", "-z", "separate-code", "-o", "external", *inputs)
                        audit("external", inputs, expected)

    # HI20 and LO12_I use a zero symbol value, unlike the weak
    # transfer itself. Exercise both sides of the signed x0 range.
    for addend in [-2049, -2048, 0, 2047, 2048]:
        name = f"weak-immediate-{addend}"
        obj = assemble(args.clang, "riscv64", name, f"""
.weak optional
.globl _start, lower
_start: lui t0,%hi(optional{addend:+d})
lower:  addi t0,t0,%lo(optional{addend:+d})
    li t1,{addend}
    sub a0,t0,t1
    seqz a0,a0
    addi a0,a0,41
    li a7,93
    ecall
""", *flags)
        opts = ["--relax", obj]
        image, syms = reference(args.ref, name, 243, opts)
        pc = syms["_start"]
        if -2048 <= addend < 2048:
            require(syms["lower"] == pc and word(image, pc) == (addend % 4096 << 20 | 0x293),
                    "weak high did not relax to x0")
        else:
            require(syms["lower"] == pc+4 and word(image, pc) % 128 == 0x37,
                    "weak high lost its out-of-range addend")
        audit(name, opts, 42)
        audit_damage(args.ref, opts, image, [at(image, syms["lower"]+i) for i in [0, 2, 3]])

    # Keep a non-tail CALL with an addend and a compressible CALL_PLT
    # in an unreachable block. The data relocation must stay zero.
    source = """
.weak missing
.globl _start,site,next,done,ptr
_start:
    li a0,42
    li a7,93
    ecall
.option push
.option norvc
site:
    auipc t0,0
    jalr ra,t0,0
    .reloc site, R_RISCV_CALL, missing+8
    .reloc site, R_RISCV_RELAX
.option pop
next:
    tail missing
done:
    jal ra,missing
    ret
.data
ptr: .quad missing
.text
    la t0,ptr
"""
    obj = assemble(args.clang, "riscv64", "weak-sites", source, "-march=rv64imac", "-mabi=lp64",
                   "-fno-pic")
    for policy in ["--relax", "--no-relax"]:
        inputs = [obj, policy]
        name = "weak-sites"+policy
        image, syms = reference(args.ref, name, 243, inputs)
        site, tail, done = (syms[k] for k in ["site", "next", "done"])
        if policy == "--relax":
            require(tail == site+4 and done == tail+2 and word(image, site) == 0x8000ef and
                    word(image, tail) & 0xffff == 0xa001, "short weak calls")
        else:
            require(tail == site+8 and done == tail+8 and word(image, site) == 0x297 and
                    word(image, site+4) == 0x8280e7 and word(image, tail) == 0x317 and
                    word(image, tail+4) == 0x30067, "fixed weak calls")
        require(word(image, done) == 0xef and
                struct.unpack_from("<Q", image, at(image, syms["ptr"])) == (0,), "JAL or S")
        for tool in [args.ref, args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
            if not tool:
                continue
            if tool == args.ref:
                path = name
            else:
                path = "external"
                run(tool, "-static", "-z", "separate-code", "-o", path, *inputs)
            raw = audit(path, inputs, 42)
            addresses = symbols(path)
            begin, end = (at(raw, addresses[k][0]) for k in ["site", "done"])
            audit_damage(args.ref, inputs, raw, [begin, begin+3, end-1, end+2,
                                                 at(raw, addresses["ptr"][0])])
    for name, text, reason in [
        ("strong", source.replace(".weak", ".globl"), "unresolved"),
        ("odd", source.replace("missing+8", "missing+1"), "invalid RV64 call"),
        ("wrong", source.replace("ra,t0,0", "ra,t1,0"), "expected AUIPC/JALR"),
    ]:
        bad = assemble(args.clang, "riscv64", name, text, *flags)
        reject(args.ref, reason, bad)
    print("RV64 weak CALL, CALL_PLT and JAL, guarded C calls and zero pointers passed")
