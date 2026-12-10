"""Check where ELF section-collection reports and the linked image are written."""

import argparse
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


def observe(command, work, flags, destination, *, image_stdout=False, collect=True):
    files = [work / name for name in ("first.txt", "second.txt", "image")]
    for path in files:
        path.unlink(missing_ok=True)
    output = "-" if image_stdout else "image"
    cmd = [*command, "--gc-sections" if collect else "--no-gc-sections", *flags, "in.o", "-o", output]
    result = subprocess.run(cmd, cwd=work, capture_output=True, timeout=20)
    if result.returncode:
        raise AssertionError((cmd, result.returncode, result.stderr))
    image = result.stdout if image_stdout else files[2].read_bytes()
    if not image.startswith(b"\x7fELF") or len(image) < 64:
        raise AssertionError((cmd, image[:32]))
    if image_stdout:
        control = [*command, "--gc-sections", "in.o", "-o", "image"]
        subprocess.run(control, cwd=work, check=True, capture_output=True, timeout=20)
        if image != files[2].read_bytes():
            raise AssertionError((cmd, "stdout differs from the image written to disk"))
    marker = b".text.dead"
    for path in files[:2]:
        expected = collect and path.name == destination
        if path.exists() != expected or expected and marker not in path.read_bytes():
            raise AssertionError((cmd, path.name, destination))
    for name, stream in [("stdout", result.stdout if not image_stdout else b""), ("stderr", result.stderr)]:
        if (marker in stream) != (collect and destination == name):
            raise AssertionError((cmd, name, destination, stream[:400]))


def survey(linker, work):
    asm = '.text\n.globl _start\n_start: ret\n.section .text.dead,"ax"\nunused: ret\n'
    subprocess.run(["clang", "--target=x86_64-linux-gnu", "-x", "assembler", "-c", "-", "-o", work / "in.o"],
                   text=True, input=asm, check=True)
    count = 0
    for name, reference in [("ld.lld", reference_lld("ld.lld")), ("ld.bfd", shutil.which("ld.bfd"))]:
        if not reference:
            raise RuntimeError("GNU ld.bfd is required")
        alias = work / (name + EXE)
        if os.name == "nt":
            shutil.copy2(linker, alias)
        else:
            alias.symlink_to(linker)
        llvm = name == "ld.lld"
        default = "stdout" if llvm else "stderr"
        options = [("--no-print-gc-sections", None), ("--print-gc-sections", default)]
        if llvm:
            options += [("--print-gc-sections=", None), ("--print-gc-sections=-", default),
                        ("--print-gc-sections=first.txt", "first.txt"),
                        ("--print-gc-sections=second.txt", "second.txt")]
        for command in ([reference], [alias, "--no-fork"]):
            for first, last in itertools.product(options, repeat=2):
                for collect in (False, True):
                    observe(command, work, [first[0], last[0]], last[1], collect=collect)
                    count += 1
            if llvm and os.name == "posix":
                for stdout in ("/dev/stdout", "/dev/fd/1", "/proc/self/fd/1"):
                    for off in ("--no-print-gc-sections", "--print-gc-sections="):
                        observe(command, work, ["--print-gc-sections=" + stdout, off], None, image_stdout=True)
                        count += 2  # The image written to disk is an independent control.
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(f"{survey(args.linker.resolve(strict=True), Path(temp))} ELF report links passed")
