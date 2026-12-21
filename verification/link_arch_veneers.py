"""AArch64 caller growth, sharing, and independent range-extension audits."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_tools import assemble, distant, execute, reference, signed, word
from link_reference_tools import at, require, run, symbols


def target(image, pc):
    return pc + 4*signed(word(image, pc) & 0x3ffffff, 26)


def body(image, pc):
    return struct.unpack_from("<IIQ", image, at(image, target(image, pc)))


def inspect(args, path, inputs, positions):
    image = Path(path).read_bytes()
    run(args.ref, "--audit", path, *inputs)
    Path("stub-stripped").write_bytes(stripped(image))
    run(args.ref, "--audit-stripped", "stub-stripped", *inputs)
    audit_damage(args.ref, inputs, image, [at(image, a) for a in positions])


def veneers(args):
    def obj(name, code):
        return assemble(args.clang, "aarch64", "stub-" + name, code)

    calls = obj("calls", """
.globl _start
_start:
    mov w0,0
    bl plus
    bl plus
    bl plus+4
    mov x8,93
    svc #0
    b plus
""")
    plus = obj("plus", """
.globl plus
.type plus,%function
plus:
    add w0,w0,18
    add w0,w0,2
    ret
""")
    inputs = [calls, distant(plus, 1 << 28)]
    image, labels = reference(args.ref, "shared-body", 183, inputs)
    pc = labels["_start"]
    via = target(image, pc+4)
    other = target(image, pc+12)
    require(via == target(image, pc+8) == target(image, pc+24) and other == via+16,
            "repeated B and BL need one body per addend")
    require(body(image, pc+4)[2] == labels["plus"] and body(image, pc+12)[2] == labels["plus"]+4,
            "wrong target in shared veneer")
    if qemu := shutil.which("qemu-aarch64"):
        execute(qemu, "shared-body", 42)

    # Absolute definitions exercise both external veneer forms without
    # forcing either external linker to write a 256 MiB padding region.
    inputs = [calls, "--defsym=plus=0x21000000"]
    for name, tool in [("bald", args.bald), ("lld", args.lld)]:
        if not tool:
            continue
        for pi in [False, True]:
            path = f"stub-{name}-{pi}"
            run(tool, "-static", *(["--pic-veneer"] if pi else []), "-o", path, *inputs)
            image = Path(path).read_bytes()
            pc = symbols(path)["_start"][0]
            via = target(image, pc+4)
            other = target(image, pc+12)
            require(via == target(image, pc+8) == target(image, pc+24) and other != via,
                    "expected shared external veneer")
            require((word(image, via) == 0x58000050) != pi, "wrong external veneer form")
            inspect(args, path, inputs, [pc+4, via, via+4, via+8, other+4])

    # The first veneer moves the second branch forward by 16 bytes.
    # One target starts exactly in range and moves out of range.
    # The other starts out of range and becomes directly reachable.
    first = obj("first", ".globl _start\n_start: bl high\nb second")
    second = obj("second", ".globl second\nsecond: b low")
    Path("stubs.ld").write_text("SECTIONS { . = 0x8400000; .text : { *(.text) } }\n")
    for low in [0x400008, 0x10400008]:
        inputs = ["-T", "stubs.ld", first, second, "--defsym=high=0x21000000", f"--defsym=low={low}"]
        path = f"cascade-{low}"
        image, labels = reference(args.ref, path, 183, inputs)
        pc = labels["second"]
        require(pc == 0x8400018 and target(image, pc) == pc+8 and
                body(image, pc) == (0x58000050, 0xd61f0200, low), "incorrect veneer after growth")
        inspect(args, path, inputs, [pc, pc+8, pc+12, pc+16])
        for tool, name in [(args.bald, "bald"), (args.lld, "lld")]:
            if tool:
                run(tool, "-static", "-o", path+name, *inputs)
                external = Path(path+name).read_bytes()
                site = symbols(path+name)["second"][0]
                via = target(external, site)
                inspect(args, path+name, inputs, [site] if via == low else [site, via])
        Path("moved-stubs.ld").write_text("SECTIONS { . = 0x8401000; .text : { *(.text) } }\n")
        run(args.ref, "--audit", path, "-T", "moved-stubs.ld", *inputs[2:],
            failure="uncaught exception")
    print("AArch64 shared veneers, repeated placement and scripted external checks passed")
