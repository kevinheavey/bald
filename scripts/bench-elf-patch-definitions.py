#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Count whole-link Callgrind instructions for two successive edits of one x86-64 ELF object.

Pass one or more standalone bald-elf binaries. Use an executable TMPDIR supporting in-place
patches (e.g. tmpfs on Linux). Each run starts from a fresh cache. The first edit compares
against the original records, the next against the definitions the patch left.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def assemble(work, output, source):
    subprocess.run(["as", "-o", output, "-"], cwd=work, check=True, text=True,
                   input=source + '.section .note.GNU-stack,"",@progbits\n')


def measure(linker, work, count, growth):
    subprocess.run(["strip", "--strip-all", "-o", "bald-elf", linker], cwd=work, check=True)
    (work / "bald-elf").chmod(0o755)
    calls = "".join(f"call f{i}\nadd %eax,%edi\n" for i in range(count))
    assemble(work, "start.o", ".globl _start\n_start:\n.cfi_startproc\nxor %edi,%edi\n"
             + calls + "mov $60,%eax\nsyscall\n.cfi_endproc\n")
    args = ["./bald-elf", "--incremental", "--no-fork", "--threads=1", "--stats",
            "--eh-frame-hdr", "-o", "out", "start.o", "body.o"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for edit in range(3):
        # Rename one extra symbol so even a same-size edit needs re-placement.
        padding = "nop\n" * (growth * edit)
        functions = "".join(
            f'.section .text.f{i},"ax"\n.globl f{i}\n.type f{i},@function\nf{i}:\n'
            f'mov ${i + edit},%eax\n{padding}ret\n.size f{i},.-f{i}\n'
            for i in range(count)
        )
        assemble(work, "body.o", f".globl extra{edit}\nextra{edit}:\n" + functions)
        profile = ["valgrind", "--tool=callgrind", "--callgrind-out-file=counts"] if edit else []
        result = subprocess.run(profile + args, cwd=work, env=env, text=True, stderr=subprocess.PIPE)
        if result.returncode or (edit and "replace-link:" not in result.stderr):
            raise RuntimeError(result.stderr)
        expected = sum(range(edit, edit + count)) % 256
        actual = subprocess.run(["./out"], cwd=work).returncode
        if actual != expected:
            raise RuntimeError(f"{linker} edit {edit} returned {actual}, expected {expected}")
        if edit:
            lines = (work / "counts").read_text().splitlines()
            total, = [int(line.split()[1]) for line in lines if line.startswith("totals:")]
            print(linker, count, growth, edit, total, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linkers", nargs="+", type=Path)
    args = parser.parse_args()
    print("linker functions bytes_added_per_function edit instructions")
    for count, growth in [(2000, 0), (500, 16), (20, 0)]:
        for linker in args.linkers:
            with tempfile.TemporaryDirectory() as directory:
                measure(linker.resolve(strict=True), Path(directory), count, growth)


if __name__ == "__main__":
    main()
