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
            yield ["--error-limit=" + str(limit), *argv], errors, None

    for flags, conflict in (
        (["-shared", "-pie"], ["-shared and -pie may not be used together"]),
        (["-r", "-shared"], ["-r and -shared may not be used together", "-r and --export-dynamic may not be used together"]),
        (["-r", "--icf=all"], ["-r and --icf may not be used together"]),
        (["-r", "--gdb-index"], ["-r and --gdb-index may not be used together"]),
        (["-r", "--export-dynamic"], ["-r and --export-dynamic may not be used together"]),
    ):
        for operands, errors in (
            (["-L.", "-l:entry.o", "--just-symbols=entry.o"], conflict),
            (["-L=.", "--sysroot=.", "-l:entry.o", "missing-a.o"], [a]),
            (["--just-symbols=missing-b.o", "--just-symbols=entry.o", "-labsent", "missing-a.o"], [b, lib, a]),
            (["directories.ld", "-l:entry.o", "missing-a.o"], [a]),
        ):
            for limit in (0, 1, 2):
                expected = errors[:limit] + [LIMIT] if 0 < limit < len(errors) else errors
                yield [f"--error-limit={limit}", *flags, *operands], expected, None

    bad = "--oformat=absent"
    for verb, operands, errors in (
        ("--help", ["missing-a.o"], []),
        ("--version", ["missing-a.o"], [fmt]),
        ("-v", [], [fmt]),
        ("-v", ["--just-symbols=missing-b.o"], [fmt]),
        ("-v", ["missing-a.o"], [fmt, a]),
        ("-v", ["--just-symbols=missing-b.o", "missing-a.o"], [fmt, b, a]),
    ):
        for limit, first in product((0, 1, 2), (False, True)):
            argv = [verb, bad, *operands] if first else [bad, *operands, verb]
            expected = errors[:limit] + [LIMIT] if 0 < limit < len(errors) else errors
            yield [f"--error-limit={limit}", *argv], expected, "--help" if verb == "--help" else "--version"


def messages(stderr):
    result = []
    for line in stderr.splitlines():
        if not line or line.startswith(">>> "):
            continue
        msg = re.sub(r"^(?:ld\.lld|bald): error(?:\[[a-z-]+\])?: ", "", line).removesuffix(" (os error 2)")
        if "missing.ld" in msg and ("cannot find linker script" in msg or "cannot read linker script" in msg):
            msg = "missing explicit script"
        if "malformed.ld" in msg and (
            "unknown directive: UNKNOWN_DIRECTIVE" in msg or "unknown script command `UNKNOWN_DIRECTIVE`" in msg
        ):
            msg = "malformed positional script"
        result.append(msg)
    return result


def check(work, driver):
    out = work / "existing-output"
    sentinel = b"older linked output"
    failures = []
    cases = list(diagnostic_cases())
    replies = {}
    for request in ("--help", "--version"):
        control = subprocess.run([*driver, request], cwd=work, check=True, capture_output=True, text=True, timeout=10)
        assert control.stdout and not control.stderr
        replies[request] = control.stdout
    for argv, expected, request in cases:
        out.write_bytes(sentinel)
        run = subprocess.run([*driver, *argv, "-o", out], cwd=work, text=True, capture_output=True, timeout=10)
        actual = messages(run.stderr)
        preserved = out.is_file() and out.read_bytes() == sentinel
        if run.returncode != int(bool(expected)) or run.stdout != replies.get(request, "") or expected != actual or not preserved:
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
        # A positional script adds the only directory that contains this library.
        (work / "libs").mkdir()
        (work / "libs" / "entry.o").write_bytes((work / "entry.o").read_bytes())
        (work / "directories.ld").write_text("SEARCH_DIR(libs)\n")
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
