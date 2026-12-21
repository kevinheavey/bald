"""RV64 optional functions, weak control flow and exact instruction audits."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, execute, reference, reject, word
from link_reference_tools import at, require, run, symbols


def weak_calls(args):
    qemu = shutil.which("qemu-riscv64")
    flags = ["-march=rv64im", "-mabi=lp64"]
    start = assemble(args.clang, "riscv64", "weak-start", """
.globl _start
_start:
    call answer
    li a7,93
    ecall
""", *flags)
    for obj, source in [
        ("optional.o", """extern int optional(void) __attribute__((weak));
int answer(void) { return optional ? optional() : 42; }
"""),
        ("present.o", "int optional(void) { return 37; }\n"),
    ]:
        run(args.clang, "--target=riscv64-linux-gnu", *flags, "-O2", "-ffreestanding",
            "-fPIC", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
            "-c", "-x", "c", "-o", obj, "-", source=source)

    def audit(path, inputs, expected):
        if qemu:
            execute(qemu, path, expected)
        run(args.ref, "--audit", path, *inputs)
        image = Path(path).read_bytes()
        Path("bare").write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", "bare", *inputs)
        return image

    for policy in ["--relax", "--no-relax"]:
        for more, expected in [([], 42), (["present.o"], 37)]:
            inputs = [policy, "--gc-sections", start, "optional.o", *more]
            name = f"weak-c-{expected}{policy}"
            reference(args.ref, name, 243, inputs)
            audit(name, inputs, expected)
            for tool in [args.bald, args.lld, shutil.which("riscv64-linux-gnu-ld")]:
                if tool:
                    run(tool, "-static", "-z", "separate-code", "-o", "external", *inputs)
                    audit("external", inputs, expected)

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
