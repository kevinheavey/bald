#!/usr/bin/env python3
"""Check x86-64 static images from current objects after real incremental edits."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import require, section
from validator_edit_history import field_history, history_args, link, remember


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
    both = declarations + entry("f10(1) + f18(2) + 1")
    yield {"entry": both}, 22, "replace"
    # The unchanged weak f10 still calls f19, even after the other caller stops using it.
    yield {"b": callee + "int f18(int x) { return x * 2; }"}, 12, "replace"

    def resize(padding, addend):
        body = f'__asm__ volatile(".fill {padding},1,0x90"); return x + {addend};'
        return {"b": f"int f19(int x) {{ {body} }}\nint f18(int x) {{ return x * 2; }}"}

    # Force the callee out of its slot, move it again, then shrink it.
    # The first move leaves the return value unchanged.
    yield resize(64, 5), 12, "replace"
    yield resize(128, 8), 15, "replace"
    yield resize(0, 9), 16, "replace"
    # Drop the last root of f10 and f19, edit the dead callee, restore
    # the weak caller, then move its newly live target again.
    yield {"entry": declarations + entry("f18(2) + 1")}, 5, "replace"
    yield resize(512, 11), 5, "full"
    yield {"entry": both}, 18, "full"
    yield resize(1024, 12), 19, "replace"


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


def wrong_call(work, previous=None):
    obj = Elf((work / "a.o").read_bytes())
    (offset, kind, symbol, addend), = obj.relocations(section(obj, ".rela.text.f10"))
    require(kind == 4 and addend == -4 and obj.symbols(section(obj, ".symtab"))[symbol]["name"] == "f19",
            "expected a PLT32 call to f19")

    def call(image):
        elf = Elf(image)
        symbols = {s["name"]: s for s in elf.symbols(section(elf, ".symtab"))}
        caller = symbols["f10"]
        text = elf.sections[caller["shndx"]]
        at = text["offset"] + caller["value"] - text["addr"] + offset
        return at, caller["value"], symbols["f19"]["value"]

    current = bytearray((work / "out").read_bytes())
    at, caller, target = call(current)
    if previous is None:
        # The historical two edits can leave f19 at its old address.
        current[at] ^= 1
    else:
        old, old_caller, old_target = call(previous)
        require(old_caller == caller and old_target != target, "expected f19 to move under an unchanged f10")
        require(current[at:at + 4] != previous[old:old + 4], "unchanged call displacement after move")
        current[at:at + 4] = previous[old:old + 4]
    return current


def validate(work, validator, objects, image="out", reason=None):
    run = subprocess.run([validator, "--replaced", "--gc-sections", *history_args(work), image, *objects],
                         cwd=work, capture_output=True, text=True, timeout=30)
    expected = 1 if reason else 0
    verdict = (run.stderr.startswith("contradiction:") and reason in run.stderr
               if reason else run.stdout.startswith("verified "))
    require(run.returncode == expected and verdict,
            f"{image}: expected {expected} {reason or ''}, got {run.returncode}: {run.stdout}{run.stderr}")
    return run.stdout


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


def replay(work, history, linker, validator, counts, broken=False, snapshot=None):
    predecessors = []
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
        common = ["--no-fork", "--stats", "--threads=1", *flags]
        command = [linker, "--incremental", *common, "-o", "out", *objects]
        if snapshot:
            capture = work / f"capture-{step}"
            command = [snapshot, "run-edits", capture, *command]
        pin = link(work, command, env, route).strip()
        if broken and step == 2:
            # Never run the historical bad executable.
            validate(work, validator, objects, reason="relocation type 4")
            counts["historical call rejected"] += 1
            return
        coverage = validate(work, validator, objects)
        if snapshot:
            # A full fallback establishes a new baseline, even for the same output path.
            if route == "full":
                predecessors.clear()
            replayed = subprocess.run([validator, "--replay-capture", capture, pin, *predecessors],
                                      cwd=work, capture_output=True, text=True, timeout=30)
            require(replayed.returncode == 0 and replayed.stdout == coverage,
                    f"{history.__name__} {step}: expected {coverage}, got {replayed.stdout}{replayed.stderr}")
            predecessors.extend(["--after", capture, pin])
            counts["capture verified"] += 1
        counts[route] += 1
        if history is lost_callee and step == 2:
            check_placement(work, validator, objects, counts)
            (work / "stale").write_bytes(wrong_call(work))
            validate(work, validator, objects, "stale", "relocation type 4")
            counts["wrong call rejected"] += 1
        if history is lost_callee and step in (3, 4, 9):
            # The weak-caller Kani fixture supplies a moved f19. Here
            # require a real move and restore only the pre-move PLT32 field.
            (work / "stale").write_bytes(wrong_call(work, previous))
            validate(work, validator, objects, "stale", "relocation type 4")
            counts["stale call rejected"] += 1
        if (history is transfer and step) or (history in (detached_cycle, archive_member) and step == 3):
            (work / "stale").write_bytes(previous)
            validate(work, validator, objects, "stale", "unrelocated byte")
            counts["stale member rejected" if history is archive_member else "stale body rejected"] += 1
        remember(work, (work / "out").read_bytes(), [(name, (work / name).read_bytes()) for name in objects])
        # A cold link uses its own cache and the ordinary layout. Compare
        # verified live coverage, since addresses and spare capacity differ.
        images = ["out", "fresh"]
        if not broken:
            cold = [linker, "--no-incremental", *common, "-o", "cold", *objects]
            link(work, cold, dict(env, BALD_CACHE=str(work / f"cold-cache-{step}")), "full")
            check = subprocess.run([validator, "--invocation", *cold], cwd=work,
                                   capture_output=True, text=True, timeout=30)
            require(check.returncode == 0 and check.stdout == coverage,
                    f"{history.__name__} {step}: expected {coverage}, got {check.stdout}{check.stderr}")
            counts["cold verified"] += 1
            images.append("cold")
        # Execution is an independent cross-check after artifact validation.
        subprocess.run(["ld.bfd", *flags, "-o", "fresh", *objects], cwd=work, check=True, timeout=30)
        for image in images:
            code = subprocess.run([work / image], timeout=3).returncode
            require(code == status, f"{history.__name__} {step} {image}: expected {status}, got {code}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, help="use link_snapshot to capture and replay each GC link")
    parser.add_argument("--broken-linker", type=Path, help="also replay with bald-elf from 3cfb355188^")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 4),
                        help="edit histories to run concurrently")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    linker = args.linker.resolve()
    validator = args.validator.resolve()
    snapshot = args.snapshot.resolve() if args.snapshot else None
    broken_linker = args.broken_linker.resolve() if args.broken_linker else None

    def run_case(case):
        local = Counter()
        with tempfile.TemporaryDirectory(prefix=case.__name__) as directory:
            replay(Path(directory), case, linker, validator, local, snapshot=snapshot)
        return local

    def run_fields():
        with tempfile.TemporaryDirectory(prefix="fields") as directory:
            return Counter(field_history(linker, validator, Path(directory)))

    def run_broken():
        local = Counter()
        with tempfile.TemporaryDirectory(prefix="before-fix") as directory:
            replay(Path(directory), lost_callee, broken_linker, validator, local, broken=True)
        return local

    tasks = [*(lambda c=case: run_case(c) for case in (lost_callee, detached_cycle, transfer, archive_member)), run_fields]
    if broken_linker:
        tasks.append(run_broken)
    totals = Counter()
    workers = min(args.jobs, len(tasks))
    if workers <= 1:
        for task in tasks:
            totals.update(task())
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(task) for task in tasks]
            for future in futures:
                totals.update(future.result())
    print(dict(sorted(totals.items())))
