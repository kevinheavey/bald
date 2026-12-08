#!/usr/bin/env python3
"""Compare real incremental GC edits with independent fresh BFD links."""
import argparse
import os
import re
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import require, section
from verify_static_relink_image import compare
from static_relink_benchmark import timings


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


def verify_edit(work, linker, objects, env, stage, expected, mode="replace-link"):
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
    result = subprocess.run([linker, "--incremental", "--stats", "--no-fork", "--threads=1",
                             "--build-id=none", "-o", "out", *args], cwd=work, env=env,
                            capture_output=True, text=True, check=True)
    if stage:
        require(f"bald: {mode}:" in result.stderr, result.stderr)
    compare(work, objects, gc=True)
    for image in ("out", "fresh"):
        require(subprocess.run([work / image]).returncode == expected, image)


def history(work, linker, layout):
    objects = ["entry.o", "choose.o"]
    a = function("a", "jmp b")
    b = function("b", "mov $7,%eax\nret\ncall a")
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    if layout != "same-object":
        assemble(work, "a", a)
        assemble(work, "b", b)
        if layout.startswith("archive"):
            # The demand for b appears only after the later member a is read.
            subprocess.run(["ar", "rcs", "libcycle.a", "b.o", "a.o"], cwd=work, check=True)
            objects.append("libcycle.a")
        else:
            objects.extend(["a.o", "b.o"])
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    revisions = [False, True, False, True] if layout == "archive" else [True, False, True]
    for stage, live in enumerate(revisions):
        body = "jmp a" if live else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90") + (a + b if layout == "same-object" else ""))
        verify_edit(work, linker, objects, env, stage, 7 if live else 9)


def changed_archive(work, driver):
    # All edits here rebuild the archive itself. The direct object is unchanged.
    assemble(work, "entry", function("_start", "call a\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    assemble(work, "hold", function("hold", "mov $11,%eax\nret"))
    objects = ["entry.o", "hold.o", "lib.a"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    revisions = [(False, 7), (True, 7), (False, 7), (False, 11), (True, 11), (False, 11),
                 (True, 11), (False, None), (True, 13)]
    for stage, (calls, value) in enumerate(revisions):
        body = "jmp b" if calls else "mov $9,%eax\nret"
        assemble(work, "a", function("a", body + "\n.fill 16-(.-a),1,0x90"))
        members = ["a.o"]
        if value is not None:
            # The cold direct function had no users. The inactive member
            # introduces its first reference and is extracted on the next edit.
            target = "jmp hold" if value == 11 else f"mov ${value},%eax\nret"
            assemble(work, "b", function("b", target))
            members.append("b.o")
        (work / "lib.a").unlink(missing_ok=True)
        subprocess.run(["ar", "rcs", "lib.a", *members], cwd=work, check=True)
        verify_edit(work, driver, objects, env, stage, value if calls else 9,
                    "null-link" if stage == 3 else "replace-link")

    # b was just placed and recorded. Removing its body while a still
    # refers to it must diagnose the missing definition on both linkers.
    subprocess.run(["ar", "d", "lib.a", "b.o"], cwd=work, check=True)
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
    for binary, flags, output in [(driver, ["--incremental", "--stats", "--no-fork", "--threads=1",
                                             "--build-id=none"], "out"), ("ld.bfd", [], "fresh")]:
        result = subprocess.run([binary, *flags, "-o", output, *args], cwd=work, env=env,
                                capture_output=True, text=True)
        require(result.returncode != 0 and "undefined" in result.stderr.lower()
                and re.search(r"undefined[^\n]*\bb\b", result.stderr, re.I), result.stderr)


def two_archives(work, driver, interleaved):
    entry = function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    if interleaved:
        # This earlier request loads B independently of the later A -> B edge.
        entry += function("early", "jmp b")
    assemble(work, "entry", entry)
    assemble(work, "a", function("a", "jmp b"))
    assemble(work, "b", function("b", "mov $7,%eax\nret"))
    for name in ("a", "b"):
        subprocess.run(["ar", "rcs", name + ".a", name + ".o"], cwd=work, check=True)
    objects = ["entry.o", "b.a", "choose.o", "a.a"] if interleaved else ["entry.o", "choose.o", "a.a", "b.a"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, wanted in enumerate([True, False, True]):
        choice = "jmp a" if wanted else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", choice))
        verify_edit(work, driver, objects, env, stage, 7 if wanted else 9)
    if interleaved and driver.name == "ld.bfd":
        # Withdrawal of the sole early demand leaves only a backward use.
        assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
        args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
        bfd = subprocess.run(["ld.bfd", "-o", "fresh", *args], cwd=work, capture_output=True, text=True)
        require(bfd.returncode != 0 and "undefined reference" in bfd.stderr and "`b'" in bfd.stderr, bfd.stderr)
        # Bald's GNU driver has an explicit otherwise-undefined backward
        # fallback. Check that the ordinary positional proof hands this case
        # back to the full linker and preserves that existing behavior.
        subprocess.run([driver, "--no-fork", "--threads=1", "--build-id=none", "-o", "fresh-native", *args],
                       cwd=work, check=True)
        result = subprocess.run([driver, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none",
                                 "-o", "out", *args], cwd=work, env=env, capture_output=True, text=True, check=True)
        require("a strong demand reaches an earlier unselected archive" in result.stderr, result.stderr)
        def program_symbols(path):
            image = Elf(path.read_bytes())
            return sorted((s["name"], s["type"], s["bind"], s["size"]) for s in image.symbols(section(image, ".symtab"))
                          if s["name"] in {"_start", "choose", "a", "b"})
        require(program_symbols(work / "fresh-native") == program_symbols(work / "out"), "backward fallback symbols")
        for filename in ("fresh-native", "out"):
            require(subprocess.run([work / filename]).returncode == 7, "backward fallback execution")


def archive_dead_demand(work, driver):
    # Archive extraction happens before GC. Even a relocation in dead code
    # can pull a member whose GNU-retained byte survives in the image.
    root = function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    keep = '.section .rodata.keep,"aR",@progbits\n.globl keep\nkeep: .byte 23\n'
    marker = '.section .rodata.marker,"aR",@progbits\n.globl marker\nmarker: .byte 37\n'
    assemble(work, "entry", root + keep)
    assemble(work, "a", function("a", "mov $7,%eax\nret") + marker)
    subprocess.run(["ar", "rcs", "lib.a", "a.o"], cwd=work, check=True)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, (live, dead) in enumerate([(True, True), (False, True), (False, False), (False, True), (True, False)]):
        choice = "jmp a" if live else "mov $9,%eax\nret"
        unused = function("unused", "jmp a" if dead else "ret")
        assemble(work, "choose", function("choose", choice) + unused)
        verify_edit(work, driver, ["entry.o", "choose.o", "lib.a"], env, stage, 7 if live else 9)


def weak_archive(work, driver, cold_selected):
    entry = function("_start", "call choose\nmov slot(%rip),%rax\ntest %rax,%rax\nsetne %dil\nmovzbl %dil,%edi\nmov $60,%eax\nsyscall")
    pointer = '.weak optional\n.section .rodata.slot,"a",@progbits\n.globl slot\nslot: .quad optional\n'
    assemble(work, "entry", entry + pointer)
    member = function("optional", "ret").replace(".globl optional", ".weak optional")
    assemble(work, "member", member)
    subprocess.run(["ar", "rcs", "lib.a", "member.o"], cwd=work, check=True)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    revisions = [cold_selected, not cold_selected, cold_selected, not cold_selected]
    for stage, wanted in enumerate(revisions):
        # The weak pointer participates in section GC and cannot extract a
        # member. A separate, GC-dead strong use determines selection.
        dead = function("unused", "jmp optional" if wanted else "ret")
        assemble(work, "choose", function("choose", "ret") + dead)
        verify_edit(work, driver, ["entry.o", "choose.o", "lib.a"], env, stage, int(wanted))
        image = Elf((work / "out").read_bytes())
        rows = [r for r in image.symbols(section(image, ".symtab")) if r["name"] == "optional"]
        require(len(rows) == int(wanted or driver.name == "ld.lld"), "wrong number of weak symbol rows after edit")
        if rows:
            require(bool(rows[0]["shndx"]) == wanted and rows[0]["bind"] == 2, "weak binding after edit")


def standalone(work, linker):
    objects = ["entry.o", "choose.o", "leaf.o", "other.o"]
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    assemble(work, "leaf", function("leaf", "mov $7,%eax\nret"))
    assemble(work, "other", function("other", "mov $11,%eax\nret"))
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, target in enumerate([None, "leaf", "other", None]):
        body = f"jmp {target}" if target else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90"))
        verify_edit(work, linker, objects, env, stage, {None: 9, "leaf": 7, "other": 11}[target])


def ordered_archive(work, driver, operands, earlier=0, live_loser=False):
    # The retained byte makes extraction observable even when another
    # object's strong definition wins and this member's function is dead.
    for name, binding, value in (("weak", "weak", 7), ("strong", "global", 5)):
        marker = (f".{binding} pick\n.set pick,{name}\n"
                  f'.section .rodata.{name},"aR",@progbits\n.globl pulled_{name}\npulled_{name}: .byte {value}\n')
        assemble(work, name, function(name, f"mov ${value},%eax\nret") + marker)
        subprocess.run(["ar", "rcs", name + ".a", name + ".o"], cwd=work, check=True)
    prologue = "call strong\n" if live_loser else ""
    assemble(work, "entry", function("_start", prologue + "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    objects = ["entry.o", *operands[:earlier], "choose.o", *operands[earlier:]]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, demand in enumerate((False, True, False)):
        call = "call weak\njmp pick" if live_loser else "jmp pick"
        body = call if demand else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90"))
        result = subprocess.run([driver, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none",
                                 "-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", "-o", "out", *objects],
                                cwd=work, env=env, capture_output=True, text=True, check=True)
        # BFD needs the request first to reproduce LLD's retained lazy
        # provider. Native LLD below receives the actual command-line order.
        compare(work, ["entry.o", "choose.o", *operands] if earlier else objects, gc=True)
        expected = (7 if operands == ("weak.a", "strong.a") else 5) if demand else 9
        require(subprocess.run([work / "out"]).returncode == expected, operands)
        if driver.name == "ld.lld":
            subprocess.run(["ld.lld", "-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start",
                            "-o", "fresh-lld", *objects], cwd=work, check=True)
            def visible(path):
                elf = Elf(path.read_bytes())
                return {(s["name"], s["bind"], s["type"], s["size"]) for s in elf.symbols(section(elf, ".symtab"))
                        if s["name"] in {"pick", "strong", "weak", "pulled_weak", "pulled_strong"}}
            require(visible(work / "out") == visible(work / "fresh-lld"), operands)
            require(subprocess.run([work / "fresh-lld"]).returncode == expected, operands)
        if stage:
            require("bald: replace-link:" in result.stderr, result.stderr)


def duplicate_archive(work, driver):
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    for name, value in [("left", 5), ("right", 7)]:
        assemble(work, name, function(name, f"mov ${value},%eax\nret") + f".globl pick\n.set pick,{name}\n")
        subprocess.run(["ar", "rcs", name + ".a", name + ".o"], cwd=work, check=True)
    objects = ["entry.o", "choose.o", "left.a", "right.a"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, choice in enumerate(["mov $9,%eax\nret", "jmp left"]):
        assemble(work, "choose", function("choose", choice))
        verify_edit(work, driver, objects, env, stage, 5 if stage else 9)
    assemble(work, "choose", function("choose", "call left\njmp right"))
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
    for binary, options, out in [(driver, ["--incremental", "--no-fork", "--threads=1", "--build-id=none"], "out"),
                                 ("ld.bfd", [], "fresh")]:
        result = subprocess.run([binary, *options, "-o", out, *args], cwd=work, env=env,
                                capture_output=True, text=True)
        require(result.returncode != 0 and re.search(r"(duplicate|multiple definition).*\bpick\b", result.stderr, re.I),
                result.stderr)


def benchmark(root, baseline, candidate, pairs, extra, layout, calibrate):
    # Use the normal spacing policy for timings. Assembly and editing are
    # outside the clock, and both binaries see the same paths and input bytes.
    assemble(root, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    assemble(root, "a", function("a", "jmp b"))
    assemble(root, "b", function("b", "mov $7,%eax\nret\ncall a"))
    objects = ["a.o", "b.o"]
    if layout == "archive":
        subprocess.run(["ar", "rcs", "cycle.a", "b.o", "a.o"], cwd=root, check=True)
        objects = ["cycle.a"]
    others = [f"hold{i}" for i in range(extra)]
    for name in others:
        assemble(root, name, function(name, "ret"))
    variants = []
    for body in ("jmp a", "mov $9,%eax\nret", "mov $10,%eax\nret"):
        assemble(root, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90"))
        variants.append((root / "choose.o").read_bytes())
    stages = [("cold", 0, ()), ("null", None, ("null-link",)), ("remove", 1, ("replace-link",)),
              ("byte edit", 2, ("patch-link", "replace-link")), ("restore", 0, ("replace-link",))]
    args = ["--incremental", "--no-fork", "--threads=1", "--build-id=none", "-static", "--gc-sections",
            "--eh-frame-hdr", "-e", "_start", "-o", "out", "entry.o", "choose.o", *objects,
            *[name + ".o" for name in others]]
    inputs = [("choose.o", data) for data in variants]
    label = f"{layout}, {extra} unrelated objects, {candidate.name}"
    structural = {"remove", "restore"} if layout == "archive" else set()
    if calibrate:
        baseline_stages = [(stage, edit, () if stage in structural else modes) for stage, edit, modes in stages]
        timings(root, (baseline, baseline), args, inputs, baseline_stages, pairs, "baseline repeatability, " + label)
    timings(root, (baseline, candidate), args, inputs, stages, pairs, label, structural)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path)
    parser.add_argument("--benchmark-against", type=Path)
    parser.add_argument("--benchmark-layout", choices=("direct", "archive"), default="direct")
    parser.add_argument("--calibrate", action="store_true", help="measure baseline against itself before comparing binaries")
    parser.add_argument("--benchmark-driver", choices=("ld.bfd", "ld.lld"), default="ld.bfd")
    parser.add_argument("--pairs", type=int, default=40)
    parser.add_argument("--other-objects", type=int, default=120)
    args = parser.parse_args()
    if args.pairs < 1 or args.other_objects < 0:
        parser.error("pairs must be positive and other-objects must be nonnegative")
    binary = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for flavor in ("ld.bfd", "ld.lld"):
            driver = root / flavor
            driver.symlink_to(binary)
            for layout in ("same-object", "separate-objects", "archive", "archive-cold-live", "changed-archive", "dead-demand", "weak-archive", "weak-cold-empty", "two-archives", "interleaved", "standalone"):
                work = root / (flavor + "-" + layout)
                work.mkdir()
                if layout == "standalone":
                    standalone(work, driver)
                elif layout == "changed-archive":
                    changed_archive(work, driver)
                elif layout in ("two-archives", "interleaved"):
                    two_archives(work, driver, layout == "interleaved")
                elif layout in ("weak-archive", "weak-cold-empty"):
                    weak_archive(work, driver, layout == "weak-archive")
                elif layout == "dead-demand":
                    archive_dead_demand(work, driver)
                else:
                    history(work, driver, layout)
        for flavor in ("ld.bfd", "ld.lld"):
            for operands in (("weak.a", "strong.a"), ("strong.a", "weak.a"), ("weak.a", "strong.o"), ("strong.o", "weak.a")):
                work = root / (flavor + "-" + "-".join(operands))
                work.mkdir()
                ordered_archive(work, root / flavor, operands)
        for flavor in ("ld.bfd", "ld.lld"):
            work = root / f"live-losing-alias-{flavor}"
            work.mkdir()
            ordered_archive(work, root / flavor, ("strong.o", "weak.a"), live_loser=True)
        for operands in (("weak.a", "strong.a"), ("strong.a", "weak.a")):
            for earlier in (1, 2):
                work = root / f"backward-{operands[0]}-{earlier}"
                work.mkdir()
                ordered_archive(work, root / "ld.lld", operands, earlier)
        work = root / "duplicate"
        work.mkdir()
        duplicate_archive(work, root / "ld.bfd")
    print("Verified 90 GC images with 66 structural patches and two null archive edits, 42 archive-order images with 28 structural patches, a duplicate-definition error and a backward-demand control.", flush=True)
    if args.benchmark_against:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            drivers = []
            for name, path in (("baseline", args.benchmark_against), ("candidate", binary)):
                (root / name).mkdir()
                driver = root / name / args.benchmark_driver
                driver.symlink_to(path.resolve(strict=True))
                drivers.append(driver)
            benchmark(root, *drivers, args.pairs, args.other_objects, args.benchmark_layout, args.calibrate)


if __name__ == "__main__":
    main()
