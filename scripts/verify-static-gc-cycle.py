#!/usr/bin/env python3
"""Compare real incremental GC edits with independent fresh BFD links."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from static_elf_verification import require
from verify_static_relink_image import compare


def function(name, body):
    return f""".section .text.{name},"ax",@progbits
.globl {name}
.type {name},@function
{name}:
.cfi_startproc
{body}
.cfi_endproc
.size {name},.-{name}
"""


def assemble(work, name, functions):
    source = functions + '\n.section .note.GNU-stack,"",@progbits\n'
    subprocess.run(["as", "-o", name + ".o"], input=source, cwd=work, text=True, check=True)


def history(work, linker, layout):
    objects = ["entry.o", "choose.o"]
    a = function("a", "jmp b")
    b = function("b", "mov $7,%eax\nret\ncall a")
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    if layout != "same-object":
        assemble(work, "a", a)
        assemble(work, "b", b)
        if layout == "archive":
            # The demand for b appears only after the later member a is read.
            subprocess.run(["ar", "rcs", "libcycle.a", "b.o", "a.o"], cwd=work, check=True)
            objects.append("libcycle.a")
        else:
            objects.extend(["a.o", "b.o"])
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, live in enumerate([False, True] if layout == "archive" else [True, False, True]):
        body = "jmp a" if live else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90") + (a + b if layout == "same-object" else ""))
        result = subprocess.run([linker, "--incremental", "--stats", "--no-fork", "--threads=1",
                                 "--build-id=none", "-o", "out", *args], cwd=work, env=env,
                                capture_output=True, text=True, check=True)
        if stage:
            require("bald: replace-link:" in result.stderr, result.stderr)
        compare(work, objects, gc=True)
        for image in ("out", "fresh"):
            require(subprocess.run([work / image]).returncode == (7 if live else 9), image)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path)
    binary = parser.parse_args().linker.resolve(strict=True)
    for layout in ("same-object", "separate-objects", "archive"):
        with tempfile.TemporaryDirectory() as directory:
            history(Path(directory), binary, layout)
    print("Verified three histories, eight images and five structural patches.")


if __name__ == "__main__":
    main()
