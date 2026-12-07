#!/usr/bin/env python3
"""A ladder of the simplest links, each rung adding one thing to the last.

Where Bald's time relative to Wild's jumps between two rungs, the thing that
rung adds is what Bald does badly. Every rung runs at several sizes, since a
cost can appear only once a link outgrows the cache.

Rungs (each includes everything above it):
  empty     one object: process start and exit
  objects   N objects of one empty function each, all called from the entry
  archives  the same members packed into archives of 20
  calls     each function also calls two others (cross-member relocations)
  names     long Rust-like (v0-mangled-looking) symbol names
  sections  eight functions per member, each in its own section
  unused    as many members again that nothing references
  flags     rustc's flags: --gc-sections, --build-id, -z relro/now, --strip-all
  dead      only each member's first function is reachable: GC drops the rest
  unwind    unwind info (.eh_frame, one FDE per function), as compilers emit
  deadcalls the unreachable functions call each other: dead code with relocations

  bench-ladder.py gen [--rungs a,b] [--sizes 1000,4000] [--root DIR]
  bench-ladder.py run [--rungs a,b] [--sizes 1000,4000] [--functions F] [--pairs N] [--bald BIN]
                      [--wild BIN] [--wild-cpus LIST] [--root DIR] [--phases]

Inputs are assembled from generated assembly into ROOT/RUNG-N (default
/root/scratch/ladder; keep it out of Git). `run` uses bench-synth.py's paired
fresh-output timing; each program must exit 0, so cross-calls sit behind a
branch never taken.
"""
import argparse
import importlib.util
import json
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("bench_synth", HERE / "bench-synth.py")
synth = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(synth)

RUNGS = ["empty", "objects", "archives", "calls", "names", "sections", "unused", "flags", "dead", "unwind", "deadcalls"]
DEFAULT_ROOT = Path("/root/scratch/ladder")
MEMBERS_PER_ARCHIVE = 20
FUNCTIONS_PER_SECTIONED_MEMBER = 8


def has(rung: str, feature: str) -> bool:
    return RUNGS.index(rung) >= RUNGS.index(feature)


def name_of(rung: str, rng: random.Random, member: int, function: int) -> str:
    if not has(rung, "names"):
        return f"f{member}_{function}"
    letters = "abcdefghijklmnopqrstuvwxyz0123456789_"
    tail = "".join(rng.choice(letters) for _ in range(30))
    return f"_RNvNtCs{member:08x}x_7crate{member % 997}{len(tail)}{tail}{function}f{function}"


def member_asm(rung: str, names: list[list[str]], member: int, rng: random.Random) -> str:
    lines = []
    for function, name in enumerate(names[member]):
        section = f".text.{name}" if has(rung, "sections") else ".text"
        lines += [f".section {section},\"ax\",@progbits", f".globl {name}", f".type {name},@function", f"{name}:"]
        if has(rung, "unwind"):
            lines.append("  .cfi_startproc")
        targets = []
        if has(rung, "calls") and function == 0:
            live = len(names) // 2 if has(rung, "unused") else len(names)
            targets += [names[rng.randrange(live)][0] for _ in range(2)]
        if has(rung, "sections") and function == 0 and not has(rung, "dead"):
            targets += names[member][1:]
        if has(rung, "deadcalls") and function != 0:
            targets += [names[member][1 + (function + k) % (len(names[member]) - 1)] for k in range(2)]
        if targets:
            # Never taken: the entry clears %edi, and nothing here sets it.
            lines += ["  test %edi, %edi", "  jne 1f", "  ret", "1:"] + [f"  call {target}" for target in targets]
        lines.append("  ret")
        if has(rung, "unwind"):
            lines.append("  .cfi_endproc")
        lines.append(f".size {name}, .-{name}")
    lines.append('.section .note.GNU-stack,"",@progbits')
    return "\n".join(lines) + "\n"


def entry_asm(names: list[list[str]], called: int) -> str:
    lines = [".text", ".globl _start", "_start:", "  xor %edi, %edi"]
    lines += [f"  call {names[member][0]}" for member in range(called)]
    lines += ["  mov $60, %eax", "  xor %edi, %edi", "  syscall", '.section .note.GNU-stack,"",@progbits']
    return "\n".join(lines) + "\n"


def assemble(source: Path) -> None:
    subprocess.run(["as", "--64", "-o", str(source.with_suffix(".o")), str(source)], check=True)


def generate(rung: str, size: int, root: Path, functions: int = FUNCTIONS_PER_SECTIONED_MEMBER) -> Path:
    suffix = "" if functions == FUNCTIONS_PER_SECTIONED_MEMBER else f"-f{functions}"
    directory = root / f"{rung}-{size}{suffix}"
    if (directory / "link.json").exists():
        return directory
    src = directory / "src"
    src.mkdir(parents=True, exist_ok=True)
    rng = random.Random(f"{rung}-{size}")
    members = 0 if rung == "empty" else size * (2 if has(rung, "unused") else 1)
    per = functions if has(rung, "sections") else 1
    names = [[name_of(rung, rng, member, function) for function in range(per)] for member in range(members)]
    sources = [src / "entry.s"]
    sources[0].write_text(entry_asm(names, size if members else 0))
    for member in range(members):
        path = src / f"m{member:06}.s"
        path.write_text(member_asm(rung, names, member, rng))
        sources.append(path)
    with ThreadPoolExecutor(32) as pool:
        list(pool.map(assemble, sources))
    objects = [str(source.with_suffix(".o")) for source in sources]
    inputs = objects[1:]
    if has(rung, "archives") and inputs:
        archives = []
        for start in range(0, len(inputs), MEMBERS_PER_ARCHIVE):
            archive = directory / f"lib{start // MEMBERS_PER_ARCHIVE:05}.a"
            subprocess.run(["ar", "rcs", str(archive), *inputs[start:start + MEMBERS_PER_ARCHIVE]], check=True)
            archives.append(str(archive))
        inputs = ["--start-group", *archives, "--end-group"]
    args = [objects[0], "-m", "elf_x86_64", "-static", "-e", "_start"]
    if has(rung, "flags"):
        args += ["--hash-style=gnu", "--build-id", "-z", "relro", "-z", "now", "--gc-sections", "--strip-all"]
    args += inputs
    if len(args) > 4096:
        # Past the kernel's argument limit: both linkers read a response file.
        (directory / "link.rsp").write_text("\n".join(args[1:]) + "\n")
        args = [args[0], f"@{directory / 'link.rsp'}"]
    (directory / "link.json").write_text(json.dumps({"args": args, "shared": False}, indent=1))
    print(f"{rung}-{size}: {members} members")
    return directory


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("gen", "run"))
    parser.add_argument("--rungs", default=",".join(RUNGS))
    parser.add_argument("--sizes", default="1000,4000,16000")
    parser.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    parser.add_argument("--pairs", type=int, default=11)
    parser.add_argument("--bald", default=str(synth.ROOT / "target" / "release" / "bald"))
    parser.add_argument("--wild", default=str(synth.WILD))
    parser.add_argument("--wild-cpus", default="auto")
    parser.add_argument("--phases", action="store_true")
    parser.add_argument("--functions", type=int, default=FUNCTIONS_PER_SECTIONED_MEMBER,
                        help="functions (sections) per member from the sections rung on")
    options = parser.parse_args()
    rungs = [rung for rung in options.rungs.split(",") if rung]
    for rung in rungs:
        if rung not in RUNGS:
            raise SystemExit(f"unknown rung {rung}; rungs: {', '.join(RUNGS)}")
    sizes = [int(size) for size in options.sizes.split(",") if size]
    for size in sizes:
        for rung in rungs:
            generate(rung, size, options.root, options.functions)
    if options.command == "gen":
        return
    cpus = synth.largest_cache_cpus() if options.wild_cpus == "auto" else options.wild_cpus
    sides = [("bald", options.bald, "bald"), ("wild", options.wild, f"wild@{cpus}")]
    for size in sizes:
        for rung in rungs:
            directory = generate(rung, size, options.root, options.functions)
            synth.compare(directory.name, options.root, options.pairs, sides, options.phases)


if __name__ == "__main__":
    main()
