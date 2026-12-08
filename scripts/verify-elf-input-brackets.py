"""Check ELF LLD group and library bracket diagnostics and lazy object selection."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


OPTIONS = ("--start-group", "--end-group", "--start-lib", "--end-lib")
SHORT_GROUP = {"--start-group": "-(", "--end-group": "-)"}
DIAGNOSTICS = (
    "nested --start-group", "stray --end-group", "nested --start-lib",
    "may not nest --start-lib in --start-group", "stray --end-lib",
)


def outcome(work, driver, flags, count):
    image = work / "image"
    image.unlink(missing_ok=True)
    result = subprocess.run([*driver, "-o", image, "entry.o", *flags], cwd=work,
                            capture_output=True, text=True, timeout=10)
    if result.returncode:
        require(result.returncode > 0 and not image.exists(), (driver, flags, result.stderr))
        for line in result.stderr.splitlines():
            for diagnostic in DIAGNOSTICS:
                if diagnostic in line:
                    return diagnostic
        raise ValueError(f"{driver} {flags}: unexpected diagnostic: {result.stderr}")
    elf = Elf(image.read_bytes())
    symbols = {s["name"] for s in elf.symbols(section(elf, ".symtab")) if s["shndx"]}
    require("_start" in symbols, (driver, flags, "missing entry"))
    return tuple(f"member{i}" in symbols for i in range(count))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run complete links only with this bald-elf binary")
    args = parser.parse_args()
    reference = shutil.which("ld.lld")
    require(reference, "ld.lld must be on PATH")
    if args.linker is None:
        verify_policy_harnesses(
            ("lld_input_bracket_defaults", "lld_input_bracket_step"),
            ("a lazy file outside a group", "an ungrouped lazy file can rejoin a group"),
        )
        verify_policy_harnesses(
            ("archive_group_transition",), ("the last group ID is exhausted",),
            package="bald-args-brackets", target="--lib",
        )
        linker = build_linker()
    else:
        linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-input-brackets-") as directory:
        work = Path(directory)
        bald = work / "ld.lld"
        bald.symlink_to(linker)
        trailer = '\n.section .note.GNU-stack,"",@progbits\n'
        (work / "entry.o").write_bytes(assemble(work, ".text\n.globl _start\n_start: ret" + trailer))
        for i in range(4):
            (work / f"member{i}.o").write_bytes(assemble(work, f".text\n.globl member{i}\nmember{i}: ret" + trailer))
        cases = 0
        for size in range(5):
            for sequence in product(OPTIONS, repeat=size):
                flags = []
                for i, token in enumerate(sequence):
                    spelling = SHORT_GROUP.get(token, token) if i % 2 else token
                    flags.extend((spelling, f"member{i}.o"))
                expected = outcome(work, [reference], flags, size)
                actual = outcome(work, [bald, "--no-fork", "--no-incremental", "--threads=1"], flags, size)
                require(actual == expected, (sequence, expected, actual))
                cases += 1
    print(f"Verified {cases} bracket sequences on Bald and LLVM LLD ({2 * cases} links).")


if __name__ == "__main__":
    main()
