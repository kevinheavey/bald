"""Linux x86-64. Pass Bald and optionally LinkReferenceLinker, or omit both for upstream only."""

from pathlib import Path
import re
import subprocess
import sys
import tempfile


def assemble(name, source):
    subprocess.run(["as", "--64", "-o", name], input=source, text=True, cwd=root, check=True)


def check(driver, args, error=None, member="early"):
    output = root / "out"
    output.unlink(missing_ok=True)
    result = subprocess.run([*driver, "-static", "-o", "out", *args], cwd=root,
                            text=True, capture_output=True)
    if error is None:
        if result.returncode:
            raise RuntimeError((driver, args, result.returncode, result.stderr))
        symbols = subprocess.check_output(["nm", "-g", "--defined-only", output], text=True)
        loaded = set(re.findall(r"from_(early|late)$", symbols, re.MULTILINE))
        if loaded != {member}:
            raise RuntimeError((driver, args, symbols))
    elif result.returncode <= 0 or not re.search(error, result.stderr.lower()) or output.exists():
        raise RuntimeError((driver, args, result.returncode, result.stderr))


def exercise(driver, lazy, llvm, old_binutils=False):
    # GNU skips early.a, then extracts both f and g from late.a, colliding with g.
    # LLD takes f from early.a as soon as main.o needs it, leaving late.a untouched.
    duplicate = r"(?:duplicate symbol|multiple definition).*?\bg\b"
    check(driver, ["early.a", "main.o", "late.a"], None if lazy else duplicate)
    check(driver, ["--allow-multiple-definition", "early.a", "main.o", "late.a"],
          member="early" if lazy else "late")
    check(driver, ["main.o", "late.a"], duplicate)
    check(driver, ["main.o", "early.a"])
    # Only main.o exists. A GNU reader keeps the literal backslash.
    check(driver, ["@args", "early.a"], None if llvm or old_binutils else re.escape("m\\ain.o"))
    check(driver, ["@vt"], r"main\.o\x0bearly\.a" if llvm else None)
    print(*driver, "lazy" if lazy else "eager", "LLVM" if llvm else "GNU")


with tempfile.TemporaryDirectory(dir=Path.cwd()) as directory:
    root = Path(directory)
    assemble("main.o", ".globl _start,g\n_start: call f\ng: ret\n")
    assemble("early.o", ".globl f,from_early\nfrom_early:\nf: ret\n")
    assemble("late.o", ".globl f,g,from_late\nfrom_late:\nf: ret\ng: ret\n")
    for stem in ("early", "late"):
        subprocess.run(["ar", "rcs", stem + ".a", stem + ".o"], cwd=root, check=True)
    (root / "args").write_text("'m\\ain.o'")
    (root / "vt").write_bytes(b"main.o\x0bearly.a")
    version = subprocess.check_output(["ld.bfd", "--version"], text=True).splitlines()[0].rpartition(")")[2]
    major, minor = re.search(r"(\d+)\.(\d+)", version).groups()
    exercise(["ld.bfd"], False, False, (int(major), int(minor)) < (2, 43))
    exercise(["ld.lld"], True, True)
    if len(sys.argv) > 1:
        binary = sys.argv[1]
        for name in ("bald", "ld.bfd", "ld.lld"):
            (root / name).symlink_to(Path(binary).resolve())
        exercise(["./bald"], True, False)
        exercise(["./ld.bfd"], False, False)
        exercise(["./ld.lld"], True, True)
        exercise(["./bald", "--flavor", "ld.bfd"], False, False)
        exercise(["./bald", "--flavor", "ld.lld"], True, True)
        exercise(["./ld.bfd", "-flavor", "GNU"], True, True)
        exercise(["./ld.lld", "--flavor", "ld.bfd"], False, False)
        # Selector syntax belongs to the raw driver, before response expansion.
        (root / "selector").write_text("--flavor ld.lld")
        check(["./bald", "--flavor=ld.lld"], ["main.o", "early.a"], "unknown flag: --flavor")
        for head in (["-static"], ["--flavor", "ld.lld"]):
            check(["./bald", *head, "--flavor", "ld.bfd"], ["main.o", "early.a"], "must be the first option")
        check(["./bald", "@selector"], ["main.o", "early.a"], "must be the first option")
    if len(sys.argv) > 2:
        linker = Path(sys.argv[2]).resolve()
        for name, lazy, llvm in (("bald", True, False), ("ld.lld", True, True), ("ld.bfd", False, False)):
            exercise([linker, "--driver", name], lazy, llvm)
        exercise([linker, "--driver", "bald", "--flavor", "ld.lld"], True, True)
