"""Audit AArch64 and RV64 programs that Bald patched after small edits.

The audit sees the current objects and the finished file only. It must accept
every link of a history, patched or not, and reject the file of the step before.
"""

import os
from pathlib import Path
import shutil
import subprocess

from link_arch_audit import symbol_row
from link_arch_programs import (BRANCH, FIELDS, NO_STACK, RV_FLAGS, RV_START, RV_VALUES, RV_WORK, SYMBOL, TARGETS, accept,
                                compiler, field, headers, put, reject)
from link_arch_tools import execute
from link_reference_tools import require, symbols

ROUTES = {"startup", "null-link", "patch-link", "replace-link"}
# Most stale files have a wrong field. These functions changed size or call another one.
STALE = {("other()",): SYMBOL, ("alias()",): BRANCH, ("2",): SYMBOL}
ENTRY = """
.globl _start
.type _start,%function
_start:
  bl leaf
  mov x8,#93
  svc #0
.size _start,.-_start
""" + NO_STACK


def relink(args, target, flags, inputs, status):
    """Link again over the last file and return how Bald produced the new one."""
    env = {**os.environ, "BALD_CACHE": str(Path("cache").resolve()), "BALD_INTERNAL_REPLACE_SPACING": "0"}
    p = subprocess.run([args.bald, *TARGETS[target], "--no-fork", "--incremental", "--stats", "--threads=1", "-static",
                        "--build-id=none", *flags, "-o", "edited", *inputs], env=env, capture_output=True, text=True, timeout=60)
    require(p.returncode == 0, p)
    qemu = shutil.which("qemu-" + target)
    if qemu:
        execute(qemu, "edited", status)
    words = [line.removeprefix("bald:").strip().split(":")[0] for line in p.stderr.splitlines() if line.startswith("bald:")]
    [route] = [w for w in words if w in ROUTES]
    return route


def spare_room(args, image, inputs, last):
    """Bald keeps room for edits, which is empty in a new file.

    That is a promise of Bald and not a rule for linkers. Nothing reads these
    bytes in a running program, so the audit accepts any value there.
    """
    start = field(image, 32, "Q")
    count = field(image, 56, "H")
    require(count > 4 and not any(image[start + 56*(count-4):start + 56*count]), "spare program headers")
    [text] = [p for p in headers(image, 1) if field(image, p+4) == 5]
    first, base, size = (field(image, text+i, "Q") for i in (8, 16, 32))
    code = image[first:first+size]
    end = field(image, symbol_row(image, last.encode()) + 16, "Q") + symbols("edited")[last][0] - base
    require(size - end >= 16 and not any(code[end:]), "spare code after the last function")
    for place in [start + 56*(count-1) + 24, first+size-1]:
        accept(args, put(image, place, image[place] ^ 1, "B"), inputs)


def history(args, target, steps, build, flags, last):
    Path("edited").unlink(missing_ok=True)
    shutil.rmtree("cache", ignore_errors=True)
    previous = None
    for expected, status, source in steps:
        inputs = [*flags, *build(*source)]
        route = relink(args, target, flags, inputs[len(flags):], status)
        require(route == expected, (target, source, route, expected))
        image = Path("edited").read_bytes()
        accept(args, image, inputs)
        if previous is None:
            spare_room(args, image, inputs, last)
        elif route == "null-link":
            require(image == previous, "a repeated link changed the file")
        else:
            reject(args, previous, inputs, STALE.get(source, FIELDS))
        previous = image


def edits(args):
    if not args.bald:
        return
    arm = compiler(args, "aarch64", "-fno-pic")
    ends = [arm("entry", ENTRY, language="assembler"),
            arm("other", "int other(void) { return 9; } int alias(void) { return 13; }")]

    def leaf(value):
        return [ends[0], arm("leaf", "int other(void); int alias(void); int leaf(void) { return %s; }" % value), ends[1]]

    history(args, "aarch64", [
        ("startup", 1, ("1",)), ("patch-link", 4, ("4",)), ("null-link", 4, ("4",)), ("startup", 9, ("other()",)),
        ("startup", 13, ("alias()",)), ("startup", 2, ("2",)), ("patch-link", 3, ("3",))], leaf, [], "alias")

    for compressed, relax in [(False, False), (True, True)]:
        build = compiler(args, "riscv64", "-march=rv64imc" if compressed else "-march=rv64im", *RV_FLAGS)
        start = build("start", RV_START, language="assembler-with-cpp")

        def program(delta, callee):
            return [start, build("work", RV_WORK.replace("calc", callee)),
                    build("values", RV_VALUES.replace("delta = 16", f"delta = {delta}"))]

        history(args, "riscv64", [
            ("startup", 42, (16, "calc")), ("patch-link", 45, (19, "calc")), ("null-link", 45, (19, "calc")),
            ("startup", 46, (19, "other")), ("patch-link", 44, (17, "other")), ("startup", 43, (17, "calc"))],
            program, ["--relax" if relax else "--no-relax"], "other")
    print("Patched AArch64 and RV64 programs passed, and the files they replaced failed")
