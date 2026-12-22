"""Optional exhaustive and seeded comparisons for RV64 and AArch64."""

import argparse
from contextlib import chdir
from itertools import product
import os
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from link_arch_audit import stripped
from link_arch_cross import program
from link_arch_global import shared_slots
from link_arch_large import branches
from link_arch_matrix import tool
from link_arch_objects import objects
from link_arch_tools import assemble, execute, reference, reject
from link_reference_tools import require, run


def moving_targets(args):
    """Both source and target move when any of three tails shortens."""
    qemu = tool("qemu-riscv64")
    base = 0x601000
    linked = rejected = 0
    for code, field, span in [("BRANCH", ".word 0x63", 4096),
                              ("RVC_BRANCH", ".2byte 0xc001", 256),
                              ("JAL", ".word 0x6f", 1048576),
                              ("RVC_JUMP", ".2byte 0xa001", 2048)]:
        obj = assemble(args.clang, "riscv64", "moving-" + code, f"""
.option relax
.globl _start, stop, fixed, head, dest
_start:
    tail stop
    tail stop
stop:
    .word 0x413
fixed:
    .reloc ., R_RISCV_{code}, dest
    {field}
    ebreak
.section .finish,"ax",@progbits
head: tail dest
dest:
    li a0,42
    li a7,93
    ecall
""", "-march=rv64gc")
        for side, margin in product([-1, 1], [-20, -14, -10, -6, -4, -2, 0, 2, 4, 6, 10, 12, 14, 16]):
            start = base + 4 + side*span + margin
            text = f".text {base} : {{ *(.text) }}"
            finish = f".finish {start} : {{ *(.finish) }}"
            parts = [text, finish] if side > 0 else [finish, text]
            Path("moving.ld").write_text("SECTIONS { " + " ".join(parts) + " }")
            opts = ["--gc-sections", "-T", "moving.ld", obj]
            # The word clearing s0 precedes the transfer in every layout.
            legal = [(a+b+c, a+b, c) for a, b, c in product([2, 4, 8], repeat=3)
                     if -span <= start+c-(base+4+a+b) < span]
            if not legal:
                reject(args.ref, "distant", *opts)
                rejected += 1
                continue
            name = f"moving-{code}-{side}-{margin}"
            raw, labels = reference(args.ref, name, 243, opts)
            left = labels["stop"] - labels["_start"]
            right = labels["dest"] - labels["head"]
            require(labels["_start"] == base and labels["head"] == start and
                    (left+right, left, right) in legal and left+right == min(legal)[0],
                    (name, labels, min(legal)))
            Path("moving-bare").write_bytes(stripped(raw))
            run(args.ref, "--audit-stripped", "moving-bare", *opts)
            execute(qemu, name, 42)
            linked += 1
    require((linked, rejected) == (88, 24), (linked, rejected))
    print(linked, "minimum-size moving targets and", rejected, "infeasible placements passed", flush=True)


def layouts(args):
    tool("qemu-riscv64")
    checks = 0
    # Each symbol independently admits either two or three instruction widths.
    for first, second in [(19, 23), (42, 15), (18, 64), (64, 68)]:
        checks += shared_slots(args, first, second, sweep=True)
        print(checks, "RV64 minimum-size links passed", flush=True)
    require(checks == 320, checks)
    moving_targets(args)


def extensions(file):
    text = run("riscv64-linux-gnu-readelf", "-A", file)
    match = re.search(r'Tag_RISCV_arch: "rv64([^"]+)"', text)
    require(match, (file, text))
    entries = {}
    for part in match[1].split("_"):
        tag = re.fullmatch(r"([a-z][a-z0-9]*?)([0-9]+)p([0-9]+)", part)
        require(tag and tag[1] not in entries, (file, part))
        entries[tag[1]] = (int(tag[2]), int(tag[3]))
    return entries


def isa(args):
    tool("qemu-riscv64")
    gnu = tool("riscv64-linux-gnu-ld")
    variants = [
        "rv64i", "rv64imafdc_zba_zbb_zbc_zbs", "rv64gc_zicond_zihintpause_zawrs",
        "rv64i_zicsr_zifencei_zicbom_zicboz", "rv64gcv_zvbb", "rv64im_zmmul",
        "rv64i_zca_zcb", "rv64ic_zba_zbb", "rv64i_zk", "rv64imafdc_zfhmin_zfa",
        "rv64im_zve32x", "rv64gc_zacas", "rv64g_zve64f", "rv64gc_zvknc", "rv64gc_zihintntl",
    ]

    def obj(name, arch, source, gas):
        flags = ["-march=" + arch, "-mabi=lp64"]
        if not gas:
            return assemble(args.clang, "riscv64", name, source, *flags)
        run("riscv64-linux-gnu-as", "-misa-spec=20191213", *flags,
            "-o", name + ".o", "-", source=source + "\n")
        return name + ".o"

    checks = 0
    for i, arch in enumerate(variants):
        other = variants[(i+7) % len(variants)]
        for gas in [False, True]:
            first = obj("entry", arch, ".globl _start\n_start: call answer\nli a7,93\necall", gas)
            second = obj("worker", other, ".globl answer\nanswer: li a0,42\nret", not gas)
            expected = extensions(first)
            for name, version in extensions(second).items():
                expected[name] = max(version, expected.get(name, (0, 0)))
            for flag in ["--relax", "--no-relax"]:
                path = f"mixed-{i}-{gas}{flag}"
                program(args, "riscv64", 243, path, [flag, first, second], gnu=gnu)
                actual = extensions(path)
                require(actual == expected, (arch, other, gas, flag, actual, expected))
                checks += 4
    require(checks == 240, checks)
    print(checks, "RV64 mixed ISA links passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path, default=Path("target/debug/bald-elf"))
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--clang", default=os.getenv("CLANG") or shutil.which("clang-22") or "clang")
    parser.add_argument("--suite", choices=["layouts", "isa", "objects", "branches", "all"], default="all")
    parser.add_argument("--arch", choices=["aarch64", "riscv64"], help="limit objects and branches")
    group = parser.add_argument_group("four-object comparisons")
    group.add_argument("--start", type=int, default=0)
    group.add_argument("--count", type=int, default=240, help="cases per architecture")
    args = parser.parse_args()
    if args.count < 1 or args.start < 0:
        parser.error("provide a positive count and nonnegative starting index")
    args.ref = tool(args.ref.resolve())
    args.clang = tool(args.clang)
    if args.suite in ("objects", "isa", "all"):
        args.bald = tool(args.bald.resolve())
        args.lld = tool(args.lld)
    with TemporaryDirectory() as directory, chdir(directory):
        if args.suite in ("branches", "all"):
            branches(args)
        if args.suite in ("layouts", "all"):
            layouts(args)
        if args.suite in ("isa", "all"):
            isa(args)
        if args.suite in ("objects", "all"):
            objects(args)


if __name__ == "__main__":
    main()
