"""Revisit RV64 encodings after widening and failed optimistic layouts."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import cj_delta, half, jal_delta, rv_object
from link_arch_tools import distant, execute, reference, reject, word
from link_reference_tools import at, require, run, symbol_table_header


def reversed_groups(obj):
    """Keep each RELAX row attached but reverse the order of the groups."""
    image = bytearray(Path(obj).read_bytes())
    _, rows = symbol_table_header(image)
    [text] = [p for p in rows if struct.unpack_from("<I", image, p+4)[0] == 4]
    offset, size = struct.unpack_from("<QQ", image, text+24)
    groups = []
    for pos in range(offset, offset+size, 24):
        row = image[pos:pos+24]
        if struct.unpack_from("<I", row, 8)[0] == 51:
            groups[-1] += row
        else:
            groups.append(row)
    image[offset:offset+size] = b"".join(reversed(groups))
    Path("rv-reverse.o").write_bytes(image)
    return "rv-reverse.o"


def optimize(args):
    def program(name, obj, address, *extra):
        Path("rv-bound.ld").write_text(f"""
SECTIONS {{
    . = 0x401000;
    .text : {{ *(.text) }}
    . = {address};
    .finish : {{ *(.finish) }}
}}
""")
        inputs = ["-T", "rv-bound.ld", obj, finish, *extra]
        image, labels = reference(args.ref, name, 243, inputs)
        bare = Path("rv-bound-stripped")
        bare.write_bytes(stripped(image))
        run(args.ref, "--audit-stripped", bare, *inputs)
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)
        require(labels["dest"] == address and labels["_start"] == 0x401008, "boundary placement")
        return inputs, image, labels

    # Every optimistic C.J misses, even if all other pairs disappear.
    # Trying each Cartesian product before the first JAL-only solution
    # would require more than 3**30 complete links.
    many = rv_object(args, "many-far", """
.globl _start, after_calls, far_local
_start:
.rept 32
    tail far_local
.endr
after_calls:
    .space 4096
far_local:
    li a0,42
    li a7,93
    ecall
""")
    for i, obj in enumerate([many, reversed_groups(many)]):
        name = f"rv-many-{i}"
        raw, labels = reference(args.ref, name, 243, [obj])
        pc = labels["_start"]
        require(labels["after_calls"] == pc + 32*4, "expected 32 JALs")
        for off in range(pc, pc+128, 4):
            require(word(raw, off) & 4095 == 0x6f and
                    off + jal_delta(word(raw, off)) == labels["far_local"], "distant tail")
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)

    finish = rv_object(args, "finish", """
.section .finish,"ax",@progbits
.globl dest
dest: li a0,42
    li a7,93
    ecall
""")
    # The cross-section target is beyond both C.J and JAL. Start
    # optimistically and widen the whole batch without subset search.
    batch = rv_object(args, "fast", """
.globl _start, last
_start:
.rept 64
    tail dest
.endr
last: ret
""")
    remote = rv_object(args, "fast-target", """
.globl dest
dest: li a0,42
    li a7,93
    ecall
""")
    opts = ["--relax-fast", batch, distant(remote, 1 << 24)]
    raw, labels = reference(args.ref, "rv-fast", 243, opts)
    require(labels["last"] - labels["_start"] == 64*8, "lost full-width tails")
    Path("rv-fast-bare").write_bytes(stripped(raw))
    run(args.ref, "--audit-stripped", "rv-fast-bare", *opts)
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "rv-fast", 42)
    reject(args.ref, "conflicts", "--optimize-layout", *opts)
    tails = rv_object(args, "revisit", """
.globl _start, end
    tail far
_start: tail dest
end: ret
""")
    # At the optimistic placement the second tail is six bytes too far
    # forward for the smaller encoding. Restoring the first pair brings
    # it back to the last encodable halfword.
    for extent, width in [(2048, 2), (1048576, 4)]:
        for i, obj in enumerate([tails, reversed_groups(tails)]):
            name = f"revisit-{width}-{i}"
            inputs, data, labels = program(name, obj, 0x401008+extent-2, "--defsym=far=0x600000")
            pc = labels["_start"]
            require(labels["end"] == pc+width, "missed shortening after widening")
            if width == 2:
                require(cj_delta(half(data, pc)) == extent-2, "wrong C.J displacement")
            else:
                require(word(data, pc) == 0x7ffff06f, "wrong JAL displacement")
            audit_damage(args.ref, inputs, data, [at(data, pc), at(data, pc-8)])

    # The first optional deletion would break a fixed conditional
    # branch. Roll it back and still shorten the second tail.
    blocked = rv_object(args, "blocked", """
.globl _start, later, done, dest
    tail done
_start:
    .reloc ., R_RISCV_BRANCH, dest
    .word 0x63
later: tail done
done: ret
""")
    for flag, width in [("--relax", 2), ("--no-relax", 8)]:
        inputs, data, labels = program("blocked"+flag, blocked, 0x402006, flag)
        require(labels["done"] == labels["later"] + width, "lost independent tail edit")
        audit_damage(args.ref, inputs, data, [at(data, labels[k]) for k in ["_start", "later"]])
    print("RV64 renewed C.J and JAL opportunities, RELA ordering and fixed-branch recovery passed")
