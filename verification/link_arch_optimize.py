"""Revisit RV64 encodings after widening and failed optimistic layouts."""

from pathlib import Path
import shutil
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import b_delta, cj_delta, half, jal_delta, rv_object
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


def restricted(args, operation, last=""):
    return rv_object(args, "restricted", f"""
.globl _start, stop, upper, lower
_start:
.rept 64
    {operation} stop
.endr
    {last}
stop:
    .reloc ., R_RISCV_BRANCH, upper
    .word 0x1063
    .reloc ., R_RISCV_BRANCH, lower
    .word 0x1063
    li a0,42
    li a7,93
    ecall
""")


def fixed_windows(args, program):
    # Exactly one offset of stop reaches both signed B-type endpoints.
    # With the middle offset, many subsets of the 64 calls tie.
    base = 0x401000
    batch = restricted(args, "tail")
    Path("restricted.ld").write_text("SECTIONS { .text 0x401000 : { *(.text) } }")
    # Saving four bytes requires the intermediate JAL form. Saving
    # 192 requires a joint assignment when neither endpoint works.
    for saving in [0, 4, 32*6, 64*6]:
        stop = base + 64*8 - saving
        for i, obj in enumerate([batch, reversed_groups(batch)]):
            flags = ["--relax", "--relax-fast"]
            if saving == 0 and i == 1:
                flags.append("--optimize-layout")
            for flag in flags:
                name = f"rv-restricted-{saving}-{i}{flag}"
                opts = [flag, "-T", "restricted.ld", obj, f"--defsym=upper={stop+4094}",
                        f"--defsym=lower={stop+4-4096}"]
                raw, labels = reference(args.ref, name, 243, opts)
                Path("restricted-bare").write_bytes(stripped(raw))
                run(args.ref, "--audit-stripped", "restricted-bare", *opts)
                require(labels["stop"] == stop and b_delta(word(raw, stop)) == 4094 and
                        b_delta(word(raw, stop+4)) == -4096, (name, "wrong fixed branch interval"))
                if qemu := shutil.which("qemu-riscv64"):
                    execute(qemu, name, 42)

    # A call can save only four bytes. The positive branch permits
    # 130 bytes, but the best legal total is 128. Move the negative
    # target back one halfword and no assignment reaches both.
    # A compressed tail already chosen adds six bytes to all totals.
    for mixed in [False, True]:
        batch = restricted(args, "call", "tail stop" if mixed else "")
        stop = base + 64*8 - 32*4 + (2 if mixed else 0)
        delta = 4094 if mixed else 4092
        for i, obj in enumerate([batch, reversed_groups(batch)]):
            name = f"rv-words-{mixed}-{i}"
            opts = ["-T", "restricted.ld", obj, f"--defsym=upper={stop+delta}"]
            inputs = [*opts, f"--defsym=lower={stop+4-4096}"]
            raw, labels = reference(args.ref, name, 243, inputs)
            require(labels["stop"] == stop and b_delta(word(raw, stop)) == delta and
                    b_delta(word(raw, stop+4)) == -4096, (name, "wrong call savings"))
            Path("restricted-bare").write_bytes(stripped(raw))
            run(args.ref, "--audit-stripped", "restricted-bare", *inputs)
            if qemu := shutil.which("qemu-riscv64"):
                execute(qemu, name, 42)
            if not mixed:
                for flag in ["--relax", "--optimize-layout"]:
                    reject(args.ref, "distant", flag, *opts, f"--defsym=lower={stop+4-4098}")

    # A target in a separate contribution bounds the saving from
    # above. The smallest legal input puts the branch at its limit.
    for code, field, span in [("BRANCH", ".word 0x63", 4096),
                              ("RVC_BRANCH", ".2byte 0xc001", 256),
                              ("JAL", ".word 0x6f", 1048576),
                              ("RVC_JUMP", ".2byte 0xa001", 2048)]:
        obj = rv_object(args, "edge-" + code, f"""
.globl _start, stop, edge
_start:
.rept 64
    tail stop
.endr
stop:
    .word 0x413
edge:
    .reloc ., R_RISCV_{code}, dest
    {field}
    ebreak
""")
        edge = base + 64*8 - 32*6 + 4
        _, _, labels = program("rv-edge-" + code, obj, edge+span-2, entry=base)
        require(labels["edge"] == edge, "missed the last reachable halfword")

    # The destination itself moves. Only shortening its preceding
    # tail to C.J brings the target inside B-type range. Exercise a
    # named label and its equivalent section-symbol addend.
    for i, target in enumerate(["dest", ".finish+8"]):
        obj = rv_object(args, "shift", f"""
.globl _start, dest, head
_start:
    .reloc ., R_RISCV_BRANCH, {target}
    .word 0x63
.section .finish,"ax",@progbits
head: tail dest
dest:
    li a0,42
    li a7,93
    ecall
""")
        Path("shift.ld").write_text("""
SECTIONS {
    .text 0x401000 : { *(.text) }
    .finish 0x401ffc : { *(.finish) }
}
""")
        name = f"rv-moving-{i}"
        opts = ["-T", "shift.ld", obj]
        raw, labels = reference(args.ref, name, 243, opts)
        require(labels["dest"] == labels["head"]+2 and
                b_delta(word(raw, labels["_start"])) == 4094, "lost a moving target")
        Path("shift-bare").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "shift-bare", *opts)
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)

    # Both endpoint layouts miss. Only an intermediate JAL width
    # puts the computed target in range of the fixed branch.
    obj = rv_object(args, "variable-branch", """
.globl _start, stop
_start: tail stop
stop:
    .reloc ., R_RISCV_BRANCH, dest
    .word 0x63
""")
    _, _, labels = program("rv-variable-branch", obj, base+4+4094, entry=base,
                           expression="0x401000 + (SIZEOF(.text) == 8 ? 4098 : 8192)")
    require(labels["stop"] == base+4, "pruned a feasible computed placement")


def optimize(args):
    def program(name, obj, address, *extra, entry=0x401008, expression=None):
        Path("rv-bound.ld").write_text(f"""
SECTIONS {{
    . = 0x401000;
    .text : {{ *(.text) }}
    . = {expression or address};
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
        require(labels["dest"] == address and labels["_start"] == entry, "boundary placement")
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
    fixed_windows(args, program)
    # The cross-section target is beyond both C.J and JAL.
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
    for direction, pair in [
            ("forward", [batch, distant(remote, 1 << 24)]),
            ("backward", [remote, distant(batch, 1 << 24)])]:
        # Exact selection must also rule out both shorter forms for
        # the whole batch, including a gap that comes from rounding.
        exact, labels = reference(args.ref, direction, 243, pair)
        require(labels["last"] - labels["_start"] == 64*8, "lost full-width tails")
        opts = ["--relax-fast", *pair]
        fast = "rv-fast-" + direction
        raw, _ = reference(args.ref, fast, 243, opts)
        require(raw == exact, "exact and fast distant calls differ")
        Path("rv-fast-bare").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "rv-fast-bare", *opts)
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, direction, 42)
            execute(qemu, fast, 42)
    reject(args.ref, "conflicts", "--optimize-layout", *opts)
    # A fixed placement can rule out every short form in the exact
    # search. The equivalent computed address must fall back to actual
    # widening from C.J through JAL to full pairs under the fast policy.
    _, exact, labels = program("rv-fixed-script", batch, 1 << 24, entry=0x401000)
    require(labels["last"] - labels["_start"] == 64*8, "shortened a far fixed call")
    _, fast, _ = program("rv-fast-script", batch, 1 << 24, "--relax-fast", entry=0x401000,
                         expression="0x1000000 + SIZEOF(.text) - SIZEOF(.text)")
    require(fast == exact, "scripted widening changed the result")
    fixed = rv_object(args, "fixed", """
.globl _start, last
_start:
.rept 64
    tail fixed_address
.endr
last: ret
""")
    inputs = ["--defsym=fixed_address=0x1000000", fixed, distant(remote, 1 << 24)]
    _, labels = reference(args.ref, "rv-absolute-batch", 243, inputs)
    require(labels["dest"] == 1 << 24 and labels["last"] - labels["_start"] == 64*8,
            "absolute batch destination")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "rv-absolute-batch", 42)

    # Both endpoint layouts put dest two MiB away. Only the layout
    # with a two-byte jump and two-byte RET puts it within C.J reach.
    variable = rv_object(args, "variable", """
.globl _start, last
_start: tail dest
last: ret
""")
    _, raw, labels = program("rv-computed", variable, 0x401000+2046, entry=0x401000,
                             expression="0x401000 + (SIZEOF(.text) == 4 ? 2046 : 2097152)")
    require(labels["last"] == 0x401002 and cj_delta(half(raw, labels["_start"])) == 2046,
            "a size-dependent script lost a feasible short jump")

    # Changing the caller size moves a later section. At the original
    # width the target is out of range. C.J itself brings it into range.
    prefix = rv_object(args, "prefix", """
.globl _start
    nop
_start: tail dest
    .space 2044
""")
    before = rv_object(args, "before", """
.globl dest
dest: li a0,42
    li a7,93
    ecall
    .space 2048 - (. - dest)
""")
    after = rv_object(args, "after", """
.globl _start
_start: tail dest
""")
    for delta, pair in [(2046, [prefix, remote]), (-2048, [before, after])]:
        name = f"rv-cross-{delta}"
        raw, labels = reference(args.ref, name, 243, pair)
        pc = labels["_start"]
        require(labels["dest"] == pc + delta and cj_delta(half(raw, pc)) == delta,
                "pruned a feasible cross-section C.J")
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)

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
