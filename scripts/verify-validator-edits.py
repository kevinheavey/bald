#!/usr/bin/env python3
"""Check x86-64 GC images from current objects after real incremental edits."""

import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import require, section


def entry(expression, prefix=""):
    return f"""void _start(void) {{
        {prefix}
        int r = {expression};
        __asm__ volatile("syscall" :: "a"(60), "D"(r & 255));
        __builtin_unreachable();
    }}"""


def lost_callee():
    # Adapt the 3cfb355188 regression. GCC can grow _start when changing +0
    # to +1, forcing a full link. Remove some padding in the first edit so
    # the entry fits in place and both edits must use re-placement.
    declarations = "int f10(int); int f18(int);\n"
    pad = '__asm__ volatile(".fill 8,1,0x90");'
    callee = "int f19(int x) { return x + 5; }\n"
    yield {
        "a": "int f19(int); __attribute__((weak)) int f10(int x) { return f19(x) + 1; }",
        "b": callee + "int f18(int x) { return f19(x) * 2; }",
        "entry": declarations + entry("f10(1) + f18(2) + 0", pad),
    }, 21, "full"
    yield {"entry": declarations + entry("f10(1) + f18(2) + 1")}, 22, "replace"
    # The unchanged weak f10 still calls f19, even after the other caller stops using it.
    yield {"b": callee + "int f18(int x) { return x * 2; }"}, 12, "replace"


def detached_cycle():
    live = "int a(int); int choose(void) { return a(1); }"
    yield {
        "entry": "int choose(void);\n" + entry("choose()"),
        "choose": live,
        "a": "int b(int); int a(int x) { return x ? b(x - 1) : 7; }",
        "b": "int a(int); int b(int x) { return x ? a(x - 1) : 7; }",
    }, 7, "full"
    yield {"choose": "int choose(void) { return 9; }"}, 9, "replace"
    yield {"choose": live}, 7, "replace"
    yield {"b": "int a(int); int b(int x) { return x ? a(x - 1) : 11; }"}, 11, "replace"


def archive_member():
    live = "int member(void); int choose(void) { return member(); }"
    yield {
        "entry": "int choose(void);\n" + entry("choose()"),
        "choose": live,
        "member": "int member(void) { return 7; }",
    }, 7, "full"
    # Withdraw and restore the only demand, then rebuild the archive with
    # a different body under the same name at the same member offset.
    yield {"choose": "int choose(void) { return 9; }"}, 9, "replace"
    yield {"choose": live}, 7, "replace"
    yield {"member": "int member(void) { return 11; }"}, 11, "replace"


def transfer():
    weak = "__attribute__((weak)) "
    left = "int target(void) { return 7; }"
    right = "int target(void) { return 9; }"
    yield {"entry": "int target(void);\n" + entry("target()"), "a": left, "b": weak + right}, 7, "full"
    # Changing a strong definition to weak requires a new selection. Check
    # the fallback output, and make sure patching resumes on the next edit.
    yield {"a": weak + left, "b": right}, 9, "full"
    yield {"b": "int target(void) { return 13; }"}, 13, "patch"


def wrong_call(work):
    # Change just the call. The fixed linker can preserve f19 in its old
    # slot, so replaying that displacement would still be correct.
    obj = Elf((work / "a.o").read_bytes())
    (offset, kind, symbol, addend), = obj.relocations(section(obj, ".rela.text.f10"))
    require(kind == 4 and addend == -4 and obj.symbols(section(obj, ".symtab"))[symbol]["name"] == "f19",
            "expected a PLT32 call to f19")
    current = bytearray((work / "out").read_bytes())
    elf = Elf(current)
    f10, = (s for s in elf.symbols(section(elf, ".symtab")) if s["name"] == "f10")
    text = elf.sections[f10["shndx"]]
    current[text["offset"] + f10["value"] - text["addr"] + offset] ^= 1
    return current


def validate(work, validator, objects, image="out", reason=None):
    run = subprocess.run([validator, "--replaced", "--gc-sections", image, *objects],
                         cwd=work, capture_output=True, text=True, timeout=30)
    expected = 1 if reason else 0
    require(run.returncode == expected and (not reason or reason in run.stderr),
            f"{image}: expected {expected} {reason or ''}, got {run.returncode}: {run.stdout}{run.stderr}")


def check_placement(work, validator, objects, counts):
    # Independently damage the evidence used to place live functions.
    original = (work / "out").read_bytes()
    elf = Elf(original)
    table = section(elf, ".symtab")
    rows = {s["name"]: (table["offset"] + i * table["entsize"], s)
            for i, s in enumerate(elf.symbols(table))}
    row, _ = rows["f19"]
    target = rows["f10"][1]
    overlap = target["shndx"].to_bytes(2, "little") + target["value"].to_bytes(8, "little")
    ph = next(i for i, p in enumerate(elf.segments) if p["type"] == 0x6474e550)
    for offset, replacement, reason in [
        (row, bytes(4), "missing live function"),
        (row + 6, overlap, "overlapping functions"),
        (elf.phoff + ph * elf.phentsize + 4, bytes(4), "invalid PT_GNU_EH_FRAME"),
        (section(elf, ".eh_frame_hdr")["offset"] + 8, bytes(4), "wrong table size"),
    ]:
        changed = bytearray(original)
        changed[offset:offset + len(replacement)] = replacement
        (work / "damaged").write_bytes(changed)
        validate(work, validator, objects, "damaged", reason)
        counts["bad placement or header rejected"] += 1


def replay(work, history, linker, validator, counts, broken=False):
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    flags = ["-static", "--gc-sections", "--eh-frame-hdr", "--build-id=none", "-e", "_start"]
    if history is archive_member:
        # Select GNU positional extraction for both the cached and fresh links.
        (work / "ld.bfd").symlink_to(linker)
        linker = work / "ld.bfd"
    for step, (edits, status, route) in enumerate(history()):
        if step == 0:
            objects = ["member.a" if name == "member" else name + ".o" for name in edits]
        for name, source in edits.items():
            (work / (name + ".c")).write_text(source + "\n")
        subprocess.run(["gcc", "-O0", "-ffunction-sections", "-fasynchronous-unwind-tables",
                        "-fno-stack-protector", "-fcf-protection=none", "-c", *(name + ".c" for name in edits)],
                       cwd=work, check=True, timeout=30)
        if "member" in edits:
            subprocess.run(["ar", "rcs", "member.a", "member.o"], cwd=work, check=True, timeout=30)
        previous = (work / "out").read_bytes() if step else None
        run = subprocess.run([linker, "--incremental", "--no-fork", "--stats", "--threads=1", *flags,
                              "-o", "out", *objects], cwd=work, env=env, capture_output=True, text=True, timeout=30)
        marker = "bald:  startup:" if route == "full" else f"bald: {route}-link:"
        require(run.returncode == 0 and marker in run.stderr, f"{history.__name__} {step}: expected {route}\n{run.stderr}")
        if broken and step == 2:
            # Never run the historical bad executable.
            validate(work, validator, objects, reason="relocation type 4")
            counts["historical call rejected"] += 1
            return
        validate(work, validator, objects)
        counts[route] += 1
        if history is lost_callee and step == 2:
            check_placement(work, validator, objects, counts)
            (work / "stale").write_bytes(wrong_call(work))
            validate(work, validator, objects, "stale", "relocation type 4")
            counts["wrong call rejected"] += 1
        if (history is transfer and step) or (history in (detached_cycle, archive_member) and step == 3):
            (work / "stale").write_bytes(previous)
            validate(work, validator, objects, "stale", "unrelocated byte")
            counts["stale member rejected" if history is archive_member else "stale body rejected"] += 1
        # Execution is an independent cross-check after artifact validation.
        subprocess.run(["ld.bfd", *flags, "-o", "fresh", *objects], cwd=work, check=True, timeout=30)
        for image in ("out", "fresh"):
            code = subprocess.run([work / image], timeout=3).returncode
            require(code == status, f"{history.__name__} {step} {image}: expected {status}, got {code}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--broken-linker", type=Path, help="also replay with bald-elf from 3cfb355188^")
    args = parser.parse_args()
    totals = Counter()
    for case in (lost_callee, detached_cycle, transfer, archive_member):
        with tempfile.TemporaryDirectory(prefix=case.__name__) as directory:
            replay(Path(directory), case, args.linker.resolve(), args.validator.resolve(), totals)
    if args.broken_linker:
        with tempfile.TemporaryDirectory(prefix="before-fix") as directory:
            replay(Path(directory), lost_callee, args.broken_linker.resolve(), args.validator.resolve(), totals, broken=True)
    print(dict(sorted(totals.items())))
