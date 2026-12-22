"""Scratch-free JAL relays to RV64 labels outside the caller's input."""

from pathlib import Path
import shutil

from link_arch_audit import audit_damage, stripped
from link_arch_riscv import b_delta, jal_delta, rv_object
from link_arch_tools import distant, execute, reference, reject, word
from link_reference_tools import at, require, run


def next_pc(image, pc):
    insn = word(image, pc)
    require(insn & 4095 == 0x6f, "relay must preserve every register")
    return pc + jal_delta(insn)


def relays(args):
    def obj(name, source):
        return rv_object(args, "relay-" + name, source)

    # Spacing each host by half the JAL range and increasing its
    # length forces every hop, including at the negative endpoint.
    hosts = []
    for i in range(5):
        host = obj(f"host{i}", f"""
.globl begin{i},end{i}
begin{i}:
    call local{i}
local{i}:
    ret
    .rept {i}
    .word 0x13
    .endr
end{i}:
""")
        hosts.append(distant(host, 1 << 19))

    for backwards in (False, True):
        kind, opcode = ("BRANCH", 0x63) if backwards else ("JAL", 0x6f)
        # No function type or scratch register contract at land.
        finish = obj("target", f"""
.globl land
    .space {0 if backwards else 128}
land:
    mv a0,t1
    li a7,93
    ecall
""")
        caller = obj("entry", f"""
.globl _start,site
    .space {128 if backwards else 0}
_start:
    li t1,42
site:
    .reloc ., R_RISCV_{kind}, land
    .word {opcode}
    ebreak
""")
        first, last = (finish, caller) if backwards else (caller, finish)
        files = [distant(first, 1 << 19), *hosts, distant(last, 1 << 19)]
        reject(args.ref, "distant", *files)
        if not backwards:
            # A single host with no optional widths keeps the full
            # placement search small. Layout search alone cannot add
            # a relay without the explicit branch-extension option.
            mid = obj("one", """
.globl guard
    ret
guard:
""")
            small = ["--optimize-layout", files[0], distant(mid, 1 << 19), files[-1]]
            reject(args.ref, "distant", *small)
            opts = ["--extend-branches", *small]
            image, labels = reference(args.ref, "rv-one-relay", 243, opts)
            entry = next_pc(image, labels["site"])
            require(entry == labels["guard"]+4 and next_pc(image, entry) == labels["land"],
                    "layout search lost the intermediate jump")
            if qemu := shutil.which("qemu-riscv64"):
                execute(qemu, "rv-one-relay", 42)
        for flag, size in [("--relax", 6), ("--no-relax", 10)]:
            name = f"rv-relays-{backwards}{flag}"
            opts = ["--extend-branches", flag, *files]
            image, labels = reference(args.ref, name, 243, opts)
            Path("relays-bare").write_bytes(stripped(image))
            run(args.ref, "--audit-stripped", "relays-bare", *opts)
            pc = labels["site"]
            damage = [at(image, pc)]
            if backwards:
                # Inlining a jump here would require almost 512 KiB
                # of NOPs. The tail has an eight-byte guard and body.
                branch = word(image, pc)
                require(branch & 0x707f == 0x63 and 8 <= b_delta(branch) <= 12,
                        "missed compact tail for an over-aligned branch")
                pc += b_delta(branch)
                require(next_pc(image, pc-4) == pc+4, "bad caller guard")
                damage.extend([at(image, pc-4), at(image, pc)])
            reached = set()
            for _ in range(len(hosts) + 1):
                pc = next_pc(image, pc)
                if pc == labels["land"]:
                    break
                [i] = [i for i in range(len(hosts)) if labels[f"end{i}"] + 4 == pc]
                require(i not in reached and next_pc(image, pc-4) == pc+4, "bad relay guard or cycle")
                require(labels[f"end{i}"] - labels[f"begin{i}"] == size + 4*i,
                        "lost relaxation in relay host")
                reached.add(i)
                damage.extend([at(image, pc-4), at(image, pc)])
            require(len(reached) == len(hosts) and pc == labels["land"], "incomplete relay path")
            if qemu := shutil.which("qemu-riscv64"):
                execute(qemu, name, 42)
            if flag == "--relax":
                audit_damage(args.ref, opts, image, damage)
    # The site is closer to the leading edge. Rounding a prefix up to
    # the input alignment puts its first instruction out of B-type
    # range even when every earlier instruction vanishes.
    first = obj("aligned", """
.globl _start,site,end
_start:
    li t1,42
site:
    .reloc ., R_RISCV_BRANCH, land
    .word 0x63
    .space 128
end:
""")
    files = ["--extend-branches", distant(first, 1 << 19), distant(finish, 1 << 19)]
    image, labels = reference(args.ref, "rv-compact", 243, files)
    pc = labels["site"]
    island = pc + b_delta(word(image, pc))
    require(island == labels["end"] + 4 and next_pc(image, island) == labels["land"] and
            next_pc(image, island-4) == island+4, "unreachable over-aligned prefix")
    if qemu := shutil.which("qemu-riscv64"):
        execute(qemu, "rv-compact", 42)
    print("RV64 multi-input jump relays and compact guarded tails passed")


def cross_relays(args):
    # Each host straddles the positive limit of the previous jump.
    # The addresses leave room for two interior relays, while a
    # sequence of whole-input tails misses at least one signed bound.
    ends = rv_object(args, "relay-cross", """
.globl _start,site,land
_start:
    li t1,40
site:
    .reloc .,R_RISCV_JAL,land
    .word 0x6f
    ebreak
.section .finish,"ax",@progbits
land:
    # Execute both guards on sequential paths, including after GC.
    lui t0,%hi(left)
    addi t0,t0,%lo(left)
    jalr t0
    lui t0,%hi(right)
    addi t0,t0,%lo(right)
    jalr t0
    mv a0,t1
    li a7,93
    ecall
""")

    def hosts(name, first):
        return rv_object(args, name, f"""
.option norvc
.section .left,"ax",@progbits
.globl left,leftEnd,right,rightEnd
left:
    .word {first}
    .fill 29,4,0x13
    addi t1,t1,1
    ret
leftEnd:
.section .right,"ax",@progbits
right:
    .fill 30,4,0x13
    addi t1,t1,1
    ret
rightEnd:
""")

    free = hosts("relay-open", 0x13)
    # A raw JAL +128 spans every interior cut of the first host.
    fixed = hosts("relay-closed", 0x0800006f)
    for forward in (False, True):
        first, last = (".text", ".finish") if forward else (".finish", ".text")
        Path("cross.ld").write_text(f"""SECTIONS {{
    . = 0x410000; {first} : {{ *({first}) }}
    . = 0x50ffc0; .left : {{ *(.left) }}
    . = 0x60ff80; .right : {{ *(.right) }}
    . = 0x700000; {last} : {{ *({last}) }}
}}""")
        base = ["--extend-branches", "--gc-sections", "-T", "cross.ld", ends]
        reject(args.ref, "distant JAL", *base, fixed)
        name = f"rv-intermediate-{forward}"
        opts = [*base, free]
        raw, labels = reference(args.ref, name, 243, opts)
        Path("cross-bare").write_bytes(stripped(raw))
        run(args.ref, "--audit-stripped", "cross-bare", *opts)

        pc = labels["site"]
        damage = [at(raw, pc)]
        for part in (["left", "right"] if forward else ["right", "left"]):
            pc = next_pc(raw, pc)
            require(labels[part] < pc-4 and pc+4 < labels[part+"End"] and
                    next_pc(raw, pc-4) == pc+4, "missing guarded interior relay")
            damage.extend([at(raw, pc-4), at(raw, pc)])
        require(next_pc(raw, pc) == labels["land"], "wrong final relay target")
        if qemu := shutil.which("qemu-riscv64"):
            execute(qemu, name, 42)
        audit_damage(args.ref, opts, raw, damage)
    print("RV64 guarded jumps inside intervening inputs passed")
