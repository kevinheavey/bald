"""Run freestanding compiler variants through four linkers or both RV64 optimization modes."""

import argparse
from contextlib import chdir
from itertools import product
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from link_arch_cross import RUST_WORKER, program, worker_source
from link_arch_frames import rust_compiler
from link_arch_gnu64 import LOONG, POWER
from link_arch_schedule import scheduled_guards
from link_arch_virtual import virtual_objects
from link_arch_weak import GUARD, GUARD_START, PRESENT
from link_reference_tools import require, run


def tool(*names):
    for name in names:
        if path := shutil.which(name):
            # Preserve the invocation name for multicall executables such as LLD.
            return Path(path).absolute()
    raise FileNotFoundError(" or ".join(names))


def matrix(args, arch, target, machine, suite):
    prefix = arch + "-linux-gnu-"
    tool("qemu-" + target)
    policies = args.suite == "policies"
    ld = None if policies else tool(prefix + "ld")
    gcc = tool(prefix + "gcc", prefix + "gcc-14")
    compilers = [[gcc], [args.clang, "--target=" + arch + "-linux-gnu"]]
    links = 0

    def compare(name, inputs, *, frame=False, expected=42):
        nonlocal links
        modes = ["--relax-fast", "--optimize-layout"] if policies else ["--relax", "--no-relax"]
        for mode in modes:
            program(args, target, machine, name + mode, [mode, *inputs], frame=frame,
                    gnu=ld, expected=expected, external=not policies)
            links += 1 if policies else 4

    if suite == "schedule":
        scheduled_guards(gcc, compare)
        return links

    if suite == "weak":
        variants = product(compilers, ["im", "gc"], ["0", "2", "s"], ["pic", "medlow", "medany"])
        for cc, isa, opt, model in variants:
            abi = "lp64d" if isa == "gc" else "lp64"
            flags = ["-march=rv64" + isa, "-mabi=" + abi, "-O" + opt, "-ffreestanding",
                     "-ffunction-sections", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables"]
            flags += ["-fPIC"] if model == "pic" else ["-fno-pic", "-mcmodel=" + model]
            name = f"{cc[0].name}-{isa}-{opt}-{model}"
            for obj, source in [("start.o", GUARD_START), ("guard.o", GUARD), ("present.o", PRESENT)]:
                lang = "assembler" if obj == "start.o" else "c"
                run(*cc, *flags, "-x", lang, "-c", "-", "-o", obj, source=source)
            files = ["--gc-sections", "start.o", "guard.o"]
            compare(name + "-missing", files)
            compare(name + "-defined", [*files, "present.o"], expected=37)
        return links

    entry = {21: POWER, 258: LOONG,
             183: ".globl _start\n_start: bl worker\nmov x8,#93\nsvc #0\n",
             243: ".globl _start\n_start: call worker\nli a7,93\necall\n"}
    run(gcc, "-x", "assembler", "-c", "-", "-o", "start.o", source=entry[machine])
    if suite == "virtual":
        for pic, hidden in product([False, True], repeat=2):
            objects = virtual_objects(args.clang, arch, pic, hidden)
            compare(f"virtual-{pic}-{hidden}", ["--gc-sections", "start.o", *objects])
        return links

    files = ["start.o", "worker.o"]
    if suite == "rust":
        triple = arch + "-unknown-linux-gnu"
        rustc = rust_compiler(triple)
        require(rustc, "install Rust target " + triple)
        for model, frame in product(["static", "pic"], [False, True]):
            name = f"{model}-frames-{frame}"
            run(rustc, "--target", triple, "--edition=2021", "--crate-type=lib", "--emit=obj",
                "-Copt-level=2", "-Cpanic=abort", "-Crelocation-model=" + model,
                "-Cforce-unwind-tables=" + ("yes" if frame else "no"),
                "-o", "worker.o", "-", source=RUST_WORKER)
            compare(name, files, frame=frame)
            compare(name + "-gc", ["--gc-sections", *files], frame=frame)
    else:
        variants = product(compilers, "0123sz", ["static", "hidden", "public"], [False, True])
        for cc, opt, model, frame in variants:
            name = f"{cc[0].name}-{opt}-{model}-frames-{frame}"
            run(*cc, "-O" + opt, "-ffreestanding", "-fno-pic" if model == "static" else "-fPIC",
                "-fasynchronous-unwind-tables" if frame else "-fno-asynchronous-unwind-tables",
                "-ffunction-sections", "-fdata-sections", "-x", "c", "-c", "-", "-o", "worker.o",
                source=worker_source(hidden=model != "public"))
            compare(name, ["--gc-sections", *files], frame=frame)
    return links


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path, default=Path("target/debug/bald-elf"))
    parser.add_argument("--lld", default="ld.lld")
    parser.add_argument("--clang", default=os.getenv("CLANG") or shutil.which("clang-22") or "clang")
    parser.add_argument("--suite", default="all",
                        choices=["weak", "schedule", "workers", "rust", "virtual", "policies", "all"],
                        help="Use policies for both RV64 optimizers. The default runs five linker comparisons.")
    args = parser.parse_args()
    args.ref = tool(args.ref.resolve())
    if args.suite != "policies":
        args.bald = tool(args.bald.resolve())
        args.lld = tool(args.lld)
    if args.suite not in ("rust", "schedule"):
        args.clang = tool(args.clang)

    rv = [("riscv64", "riscv64", 243)]
    others = [("loongarch64", "loongarch64", 258), ("powerpc64le", "ppc64le", 21)]
    all_arches = rv + others + [("aarch64", "aarch64", 183)]
    for suite, arches, expected in [("weak", rv, 576), ("schedule", rv, 1536),
                                    ("workers", others, 576), ("rust", others, 64),
                                    ("virtual", all_arches, 32)]:
        if args.suite == "policies":
            if suite not in ("weak", "schedule", "virtual"):
                continue
            # Run both reference policies on every RV64 variant.
            arches, expected = rv, expected // 4
        elif args.suite not in ("all", suite):
            continue
        for arch, target, machine in arches:
            with TemporaryDirectory() as directory, chdir(directory):
                count = matrix(args, arch, target, machine, suite)
            require(count == expected, (arch, suite, count))
            print(arch, suite, count, "links, QEMU runs and named audits passed", flush=True)


if __name__ == "__main__":
    main()
