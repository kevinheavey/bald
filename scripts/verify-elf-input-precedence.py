"""Check which ELF LLD diagnostic phase owns a rejected link, including the final error budget."""

import argparse
from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

from reference_lld import reference_lld
from static_elf_verification import assemble


MODE = "-r and -pie may not be used together"
LIMIT = "too many errors emitted, stopping now (use --error-limit=0 to see all errors)"


def diagnostic_cases():
    a, b = ("cannot open " + name + ": No such file or directory" for name in ("missing-a.o", "missing-b.o"))
    lib = "unable to find library -labsent"
    fmt = "unknown --oformat value: absent"
    for operands, expected in (
        (["entry.o", "entry.o"], [MODE]),
        (["missing-a.o", "entry.o"], [a]),
        (["entry.o", "-l", "absent"], [lib]),
        (["-labsent", "missing-a.o", "entry.o"], [lib, a]),
        (["entry.o", "missing-a.o", "-labsent"], [a, lib]),
        (["--just-symbols=missing-b.o", "missing-a.o"], [b, a]),
        (["missing-a.o", "--just-symbols", "missing-b.o"], [a, b]),
        (["-T", "missing.ld", "entry.o"], ["missing explicit script"]),
        (["malformed.ld", "entry.o"], ["malformed positional script"]),
        (["entry.o", "malformed.ld", "missing-a.o"], ["malformed positional script", a]),
        (["--oformat=absent", "missing-a.o"], [fmt, a]),
        (["missing-a.o", "--oformat=absent"], [fmt, a]),
        (["--oformat=absent", "--oformat=binary", "missing-a.o"], [a]),
        (["--oformat=binary", "entry.o"], [MODE]),
    ):
        for limit, modes_first in product((0, 1, 2), (True, False)):
            flags = ["-r", "-pie"]
            argv = [*flags, *operands] if modes_first else [*operands, *flags]
            errors = expected[:limit] + [LIMIT] if 0 < limit < len(expected) else expected
            yield ["--error-limit=" + str(limit), *argv], errors


def messages(stderr):
    result = []
    for line in stderr.splitlines():
        if not line or line.startswith(">>> "):
            continue
        msg = re.sub(r"^(?:ld\.lld|bald): error(?:\[[a-z-]+\])?: ", "", line).removesuffix(" (os error 2)")
        if "missing.ld" in msg and ("cannot find linker script" in msg or "cannot read linker script" in msg):
            msg = "missing explicit script"
        if "malformed.ld" in msg and "unknown directive" in msg:
            msg = "malformed positional script"
        result.append(msg)
    return result


def check(work, driver):
    out = work / "existing-output"
    sentinel = b"older linked output"
    failures = []
    cases = list(diagnostic_cases())
    for argv, expected in cases:
        out.write_bytes(sentinel)
        run = subprocess.run([*driver, *argv, "-o", out], cwd=work, text=True, capture_output=True, timeout=10)
        actual = messages(run.stderr)
        preserved = out.is_file() and out.read_bytes() == sentinel
        if run.returncode != 1 or run.stdout or expected != actual or not preserved:
            failures.append((argv, expected, run.returncode, run.stdout, run.stderr, f"previous output preserved={preserved}"))
    print(f"{driver[0]}: {len(cases) - len(failures)}/{len(cases)} diagnostic precedence cases passed", flush=True)
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="also require the named and automatic Bald drivers to match")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="bald-input-phases-") as temp:
        work = Path(temp)
        (work / "entry.o").write_bytes(assemble(work, '.text\n.globl _start\n_start: ret\n'
                                               '.section .note.GNU-stack,"",@progbits\n'))
        (work / "malformed.ld").write_text("UNKNOWN_DIRECTIVE()\n")
        failures = check(work, [reference_lld("ld.lld")])
        if failures:
            raise SystemExit(f"pinned LLD disagrees with the contract: {failures[0]}")
        if args.linker:
            for name in ("ld.lld", "bald"):
                driver = work / name
                driver.symlink_to(args.linker.resolve(strict=True))
                failures.extend(check(work, [driver, "--threads=1", "--no-incremental", "--no-fork"]))
        if failures:
            raise SystemExit(f"{len(failures)} mismatches; first failing invocation: {failures[0]}")


if __name__ == "__main__":
    main()
