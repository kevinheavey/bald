#!/usr/bin/env python3
"""Compare real incremental GC edits with independent fresh BFD links."""
import argparse
import hashlib
import os
import re
import signal
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import require, section, verify_policy_harnesses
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


def assemble(work, name, functions, *, named=True):
    # Give the reverse caller search an owner for each section, as a compiler
    # would. The archive alias validator also exercises missing FILE symbols.
    owner = f'.file "{name}.s"\n' if named else ""
    source = owner + functions + '\n.section .note.GNU-stack,"",@progbits\n'
    subprocess.run(["as", "-o", name + ".o"], input=source, cwd=work, text=True, check=True)


def archive_debug_inputs(work):
    # A kept archive member and an edited direct object share one string table.
    # Four admitted edits exhaust its original reservation and then reuse its new home.
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    assemble(work, "member", function("member", "ret") +
             '.section .debug_line_str,"",@progbits\n.fill 5242880,1,65\n.byte 0\n')
    subprocess.run(["ar", "rcs", "libkept.a", "member.o"], cwd=work, check=True)
    objects = []
    # Decreasing edit sizes stay below the budget learned from the preceding patch.
    for i, size in enumerate((7, 960000, 920000, 880000, 16000)):
        value = 66 + i
        assemble(work, "choose", function("choose", f"call member\nmov ${i},%eax\nret") +
                 f'.section .debug_line_str,"",@progbits\n.fill {size},1,{value}\n.byte 0\n')
        objects.append(((work / "choose.o").read_bytes(), bytes([value]) * size + bytes(1)))
    args = ["--incremental", "--no-fork", "-static", "--gc-sections", "--eh-frame-hdr", "--build-id=sha256",
            "-e", "_start", "-o", "out", "entry.o", "choose.o", "libkept.a"]
    return args, objects


def moved_archive_debug_strings(work, driver):
    args, objects = archive_debug_inputs(work)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    previous = None
    moved = False
    for i, (data, addition) in enumerate(objects):
        (work / "choose.o").write_bytes(data)
        result = subprocess.run([driver, "--stats", "--threads=1", *args], cwd=work, env=env,
                                capture_output=True, text=True, check=True)
        elf = Elf((work / "out").read_bytes())
        strings = section(elf, ".debug_line_str")
        body = elf.body(strings)
        if previous is None:
            kept = b"A" * 5242880 + bytes(1)
            require(body in (kept + addition, addition + kept), "unexpected initial archive string table")
        else:
            require("bald: replace-link:" in result.stderr, result.stderr)
            require(body == previous[1] + addition, "a published debug string changed or disappeared")
            moved |= strings["offset"] != previous[0]
            note = section(elf, ".note.gnu.build-id")
            descriptor = note["offset"] + 16  # ELF note header and padded GNU name
            image = bytearray(elf.data)
            digest = image[descriptor:descriptor + 32]
            image[descriptor:descriptor + 32] = bytes(32)
            # Larger than 1 MiB: the digest of the pieces' digests and the length.
            pieces = b"".join(hashlib.sha256(image[at:at + (1 << 20)]).digest() for at in range(0, len(image), 1 << 20))
            require(hashlib.sha256(pieces + len(image).to_bytes(8, "little")).digest() == digest, "published ELF build ID disagrees with complete file")
        require(subprocess.run([work / "out"]).returncode == i, "wrong result from edited archive consumer")
        previous = strings["offset"], body
    require(moved, "the debug section stayed in place for every edit")


def publish(work, linker, objects, env, mode, checks, stale=None, *, emulation=None):
    if checks:
        inputs = [(name, (work / name).read_bytes()) for name in objects]
        previous = (work / "out").read_bytes() if stale else None
    interrupted = mode == "interrupted"
    if interrupted:
        env = dict(env, BALD_INTERNAL_TEST_COMMIT_CRASH="1")
    args = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", *objects]
    if emulation:
        args[:0] = ["-m", emulation]
    result = subprocess.run([linker, "--incremental", "--stats", "--no-fork", "--threads=1",
                             "--build-id=none", "-o", "out", *args], cwd=work, env=env,
                            capture_output=True, text=True, check=not interrupted)
    if interrupted:
        require(result.returncode == -signal.SIGABRT, f"expected an interrupted commit: {result.stderr}")
    elif mode:
        require(f"bald: {mode}:" in result.stderr, result.stderr)
    if checks:
        checks.check(work, inputs, mode, result.stderr, stale, previous)
    return result.stderr


def verify_edit(work, linker, objects, env, stage, expected, mode="replace-link", checks=None, stale=None, *,
                emulation=None):
    log = publish(work, linker, objects, env, mode if stage else None, checks, stale, emulation=emulation)
    compare(work, objects, gc=True)
    for image in ("out", "fresh"):
        require(subprocess.run([work / image]).returncode == expected, image)
    return log


def history(work, linker, layout, checks=None):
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
    revisions = [False, True, False, True] if layout in ("archive", "archive-staging") else [True, False, True]
    for stage, live in enumerate(revisions):
        body = "jmp a" if live else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90") + (a + b if layout == "same-object" else ""))
        if layout == "archive-staging" and stage == 2:
            temporary = work / "cache.elf-replace.tmp"
            temporary.mkdir()
            try:
                diagnostic = verify_edit(work, linker, objects, env, stage, 7 if live else 9, mode=None, checks=checks)
                require("the patched output or its state could not be written" in diagnostic, diagnostic)
                require("bald: replace-link:" not in diagnostic, diagnostic)
            finally:
                temporary.rmdir()
        else:
            verify_edit(work, linker, objects, env, stage, 7 if live else 9, checks=checks)


def changed_archive(work, driver, checks=None):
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
                    "null-link" if stage == 3 else "replace-link", checks)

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


def transferred_member(work, linker, checks=None):
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    objects = ["entry.o", "choose.o", "owners.a"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    revisions = [(False, "first", 5), (True, "first", 5), (True, "second", 7),
                 (True, "second", 11), (True, "first", 5), (False, "first", 5)]
    for stage, (calls, member, value) in enumerate(revisions):
        if stage in (0, 1, 5):
            assemble(work, "choose", function("choose", "jmp pick" if calls else "mov $9,%eax\nret"))
        if stage in (0, 2, 3, 4):
            assemble(work, member, function("pick", f"mov ${value},%eax\nret"))
            (work / "owners.a").unlink(missing_ok=True)
            subprocess.run(["ar", "rcs", "owners.a", member + ".o"], cwd=work, check=True)
        verify_edit(work, linker, objects, env, stage, value if calls else 9, checks=checks,
                    stale="pick" if stage in (2, 3, 4) else None)

    # The exclusive slot has the exact extent of the old function. A larger
    # successor must go through full placement.
    assemble(work, "choose", function("choose", "jmp pick"))
    verify_edit(work, linker, objects, env, 6, 5, checks=checks)
    assemble(work, "large", function("pick", "mov $13,%eax\nret\n.fill 48,1,0x90"))
    (work / "owners.a").unlink()
    subprocess.run(["ar", "rcs", "owners.a", "large.o"], cwd=work, check=True)
    log = verify_edit(work, linker, objects, env, 7, 13, mode=None, checks=checks)
    require("a live symbol changed its defining object" in log, log)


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


def retained_emulation(driver):
    # GNU as marks SHF_GNU_RETAIN objects with ELFOSABI_GNU. Give LLD an
    # explicit target so ABI inheritance cannot mask archive replacement.
    return "elf_x86_64" if driver.name == "ld.lld" else None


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
        verify_edit(work, driver, ["entry.o", "choose.o", "lib.a"], env, stage, 7 if live else 9,
                    emulation=retained_emulation(driver))


def weak_archive(work, driver, cold_selected, fault=None, checks=None):
    # The direct input reads an absolute address. A permanently selected
    # archive reader reconstructs that address from a PC32 field; it also
    # contains a PLT32 call after its return. BFD checks all three fields.
    entry = function("_start", "call choose\ncall observe\ncmp slot(%rip),%rax\njne 1f\ntest %rax,%rax\n"
                     "setne %dil\nmovzbl %dil,%edi\njmp 2f\n1: mov $99,%edi\n2: mov $60,%eax\nsyscall")
    pointer = '.weak optional\n.section .rodata.slot,"a",@progbits\n.globl slot\nslot: .quad optional\n'
    assemble(work, "entry", entry + pointer)
    observer = function("observe", "lea relative(%rip),%rdx\nmovslq (%rdx),%rax\nadd %rdx,%rax\nret\ncall optional@PLT")
    relative = '.weak optional\n.section .rodata.relative,"a",@progbits\n.globl relative\nrelative: .long optional - .\n'
    assemble(work, "observer", observer + relative)
    member = function("optional", "ret").replace(".globl optional", ".weak optional")
    assemble(work, "member", member)
    subprocess.run(["ar", "rcs", "lib.a", "member.o", "observer.o"], cwd=work, check=True)
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    revisions = [cold_selected, not cold_selected, cold_selected, not cold_selected]
    if fault == "quiet-missing":
        revisions = [cold_selected, not cold_selected, not cold_selected, cold_selected, not cold_selected]
    elif fault:
        revisions.append(cold_selected)
    ledger = work / "cache.elf-replace"
    previous = None
    for stage, wanted in enumerate(revisions):
        # The weak pointer participates in section GC and cannot extract a
        # member. A separate, GC-dead strong use determines selection.
        dead = function("unused", "jmp optional" if wanted else "ret")
        choose = f"mov ${int(stage == 2)},%eax\nret" if fault == "quiet-missing" else "ret"
        assemble(work, "choose", function("choose", choose) + dead)
        recovery = None
        if stage == 2 and fault:
            previous = ledger.read_bytes()
            if fault == "commit-crash":
                publish(work, driver, ["entry.o", "choose.o", "lib.a"], env, "interrupted", checks)
                recovery = "bald: fast relink declined"
            elif fault in ("missing", "quiet-missing"):
                ledger.unlink()
                recovery = "the re-placement state does not match the committed output"
            elif fault == "damaged":
                ledger.write_bytes(previous[:-1] + bytes([previous[-1] ^ 128]))
                recovery = "the matching re-placement state is malformed"
        if stage == 3 and fault == "replayed":
            ledger.write_bytes(previous)
            recovery = "the re-placement state does not match the committed output"
        log = verify_edit(work, driver, ["entry.o", "choose.o", "lib.a"], env, stage, int(wanted),
                          None if recovery else "replace-link", checks)
        if recovery:
            require(recovery in log and "bald: replace-link:" not in log, log)
            if fault == "commit-crash":
                verify_edit(work, driver, ["entry.o", "choose.o", "lib.a"], env, stage, int(wanted), "null-link", checks)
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
    emulation = retained_emulation(driver)
    target = ["-m", emulation] if emulation else []
    for stage, demand in enumerate((False, True, False)):
        call = "call weak\njmp pick" if live_loser else "jmp pick"
        body = call if demand else "mov $9,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90"))
        result = subprocess.run([driver, *target, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none",
                                 "-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start", "-o", "out", *objects],
                                cwd=work, env=env, capture_output=True, text=True, check=True)
        # BFD needs the request first to reproduce LLD's retained lazy
        # provider. Native LLD below receives the actual command-line order.
        compare(work, ["entry.o", "choose.o", *operands] if earlier else objects, gc=True)
        expected = (7 if operands == ("weak.a", "strong.a") else 5) if demand else 9
        require(subprocess.run([work / "out"]).returncode == expected, operands)
        if driver.name == "ld.lld":
            subprocess.run(["ld.lld", *target, "-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start",
                            "-o", "fresh-lld", *objects], cwd=work, check=True)
            def visible(path):
                elf = Elf(path.read_bytes())
                return {(s["name"], s["bind"], s["type"], s["size"]) for s in elf.symbols(section(elf, ".symtab"))
                        if s["name"] in {"pick", "strong", "weak", "pulled_weak", "pulled_strong"}}
            require(visible(work / "out") == visible(work / "fresh-lld"), operands)
            require(subprocess.run([work / "fresh-lld"]).returncode == expected, operands)
        if stage:
            require("bald: replace-link:" in result.stderr, result.stderr)


def lazy_chain(work, driver):
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    weak = function("weak_body", "jmp middle") + ".weak pick\n.set pick,weak_body\n"
    strong = function("strong_body", "mov $5,%eax\nret") + ".globl pick\n.set pick,strong_body\n"
    for name, source in [("weak", weak), ("strong", strong), ("middle", function("middle", "jmp leaf")),
                         ("leaf", function("leaf", "mov $7,%eax\nret"))]:
        assemble(work, name, source)
        subprocess.run(["ar", "rcs", name + ".a", name + ".o"], cwd=work, check=True)
    objects = ["entry.o", "leaf.a", "weak.a", "middle.a", "strong.a", "choose.o"]
    bfd_order = ["entry.o", "choose.o", "weak.a", "middle.a", "leaf.a", "strong.a"]
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, active in enumerate([False, True, False, True]):
        assemble(work, "choose", function("choose", "jmp pick" if active else "mov $9,%eax\nret"))
        flags = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start"]
        result = subprocess.run([driver, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none",
                                 "-o", "out", *flags, *objects], cwd=work, env=env, check=True, capture_output=True, text=True)
        if stage:
            require("bald: replace-link:" in result.stderr, result.stderr)
        subprocess.run(["ld.lld", "-o", "fresh-lld", *flags, *objects], cwd=work, check=True)
        compare(work, bfd_order, gc=True)
        for file in ["out", "fresh-lld"]:
            elf = Elf((work / file).read_bytes())
            names = {sym["name"] for sym in elf.symbols(section(elf, ".symtab"))}
            require(("weak_body" in names, "middle" in names, "leaf" in names, "strong_body" in names)
                    == (active, active, active, False), file)
            require(subprocess.run([work / file]).returncode == (7 if active else 9), file)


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


def graph_histories(root, driver):
    # Four bits describe two root edges and two archive-member edges.
    # Visit every one-bit edit from each state and immediately reverse it.
    objects = ["entry.o", "choose.o", "nodes.a"]
    linked = 0
    for initial in range(16):
        work = root / f"graph-{driver.name}-{initial}"
        work.mkdir()
        env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
        entry = function("_start", "call choose\nmov %eax,%edi\ncmpq $0,slot(%rip)\nje 1f\nor $8,%edi\n1: mov $60,%eax\nsyscall")
        assemble(work, "entry", entry + '.weak a\n.section .rodata.slot,"a",@progbits\n.globl slot\nslot: .quad a\n')
        def live(mask):
            return (bool(mask & 1 or mask & 2 and mask & 8), bool(mask & 2 or mask & 1 and mask & 4))
        def revision(mask, previous):
            nonlocal linked
            if previous is None or (previous ^ mask) & 3:
                body = f"mov ${mask & 3},%eax\nret"
                for bit, name in [(1, "a"), (2, "b")]:
                    body += "\ncall " + name if mask & bit else "\n.fill 5,1,0x90"
                assemble(work, "choose", function("choose", body))
            for bit, name, other in [(4, "a", "b"), (8, "b", "a")]:
                if previous is None or (previous ^ mask) & bit:
                    body = "ret\n" + ("call " + other if mask & bit else ".fill 5,1,0x90")
                    assemble(work, name, function(name, body))
            if previous is None or (previous ^ mask) & 12:
                subprocess.run(["ar", "rcs", "nodes.a", "a.o", "b.o"], cwd=work, check=True)
            flags = ["-static", "--gc-sections", "--eh-frame-hdr", "-e", "_start"]
            run = subprocess.run([driver, "--incremental", "--stats", "--no-fork", "--threads=1", "--build-id=none",
                                  "-o", "out", *flags, *objects], cwd=work, env=env, check=True, text=True, capture_output=True)
            if previous is not None:
                modes = ("replace-link",) if live(previous) != live(mask) else ("replace-link", "patch-link", "null-link")
                require(any(f"bald: {mode}:" in run.stderr for mode in modes), f"{initial}: {previous}->{mask}: {run.stderr}")
            compare(work, objects, gc=True)
            expected = (mask & 3) | (8 if live(mask)[0] else 0)
            for output in ("out", "fresh"):
                require(subprocess.run([work / output]).returncode == expected, f"{output} for graph {mask}")
            linked += 1
        revision(initial, None)
        for bit in (1, 2, 4, 8):
            neighbor = initial ^ bit
            revision(neighbor, initial)
            revision(initial, neighbor)
    return linked


def first_codegen_unit(work, driver):
    env = dict(os.environ, BALD_CACHE=str(work / "cache"))
    assemble(work, "entry", function("_start", "call choose\nmov %eax,%edi\nmov $60,%eax\nsyscall"))
    assemble(work, "change.rcgu", function("change", "mov $9,%eax\nret"))
    for step, added in enumerate((False, True, False, True)):
        body = "jmp change" if added else "mov $7,%eax\nret"
        assemble(work, "choose", function("choose", body + "\n.fill 16-(.-choose),1,0x90"))
        inputs = ["entry.o", "choose.o"] + (["change.rcgu.o"] if added else [])
        verify_edit(work, driver, inputs, env, step, 9 if added else 7)
        if step == 0:
            require(not (work / "cache.elf-churn").exists(), "ordinary cold command wrote a separate churn record")


def benchmark(root, baseline, candidate, pairs, extra, layout, calibration_pairs, default_threads=False):
    # Use the normal spacing policy for timings. Assembly and editing are
    # outside the clock, and both binaries see the same paths and input bytes.
    if layout == "debug-strings":
        args, objects = archive_debug_inputs(root)
        if not default_threads:
            args.append("--threads=1")
        stages = [(name, i, ("replace-link",) if i else ()) for i, name in
                  enumerate(("cold", "append", "append again", "move", "append after move"))]
        timings(root, (baseline, candidate), args, [("choose.o", data) for data, _ in objects], stages, pairs,
                f"kept archive debug strings, {candidate.name}", calibration_pairs=calibration_pairs)
        return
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
    threads = [] if default_threads else ["--threads=1"]
    args = ["--incremental", "--no-fork", *threads, "--build-id=none", "-static", "--gc-sections",
            "--eh-frame-hdr", "-e", "_start", "-o", "out", "entry.o", "choose.o", *objects,
            *[name + ".o" for name in others]]
    inputs = [("choose.o", data) for data in variants]
    policy = "default workers" if default_threads else "one worker"
    label = f"{layout}, {extra} unrelated objects, {candidate.name}, {policy}"
    structural = {"remove", "restore"} if layout == "archive" else set()
    timings(root, (baseline, candidate), args, inputs, stages, pairs, label, structural, calibration_pairs)


def proofs():
    root = Path(__file__).resolve().parents[1]
    for model, answers in [
        ("static-section-gc", ["unsat"] * 4), ("static-gc-detached", ["unsat"] * 4),
        ("static-archive-selection", ["unsat"] * 5), ("static-archive-history", ["unsat"] * 2 + ["sat"] * 3),
        ("static-archive-commit", ["unsat", "unsat", "sat"]),
    ]:
        checked = subprocess.run(["z3", root / "verification" / (model + ".smt2")],
                                 capture_output=True, text=True, check=True)
        require(checked.stdout.splitlines() == answers, f"{model}: {checked.stdout}")
    for crate, target, harnesses, covers in [
        ("bald-input-cache-check", "--tests", ["committed_revision_round_trips_and_rejects_a_corrupt_byte"],
         ["damaged cold marker rejects the cache", "damaged required marker rejects the cache"]),
        ("bald-input-cache-format", "--tests", ["cached_churn_identity_belongs_to_the_recorded_strict_command"],
         ["ordinary full command certifies both argument hashes", "positional rename invalidates the certificate"]),
        ("bald-input-facts", "--tests", ["standalone_function_rejects_another_contribution"],
         ["ordinary standalone function certified"]),
        ("bald-gc-edges", "--lib", ["reachable_sections_are_exactly_the_least_closed_set"],
         ["an unrooted mutual cycle stays dead"]),
        ("bald-elf-replace-reach", "--tests", ["positional_members_match_fresh_command_line_scan",
         "winning_definition_agrees_with_ranking_the_loaded_owners", "elf_relocation_rows_determine_live_sections"],
         ["a backward demand misses a passed archive", "two selected strong definitions conflict",
         "reachable truncated relocation table"]),
        ("bald-elf-replace-moves", "--tests", ["archive_patch_matches_fresh_scans_after_two_edits",
         "weak_pointer_bytes_follow_archive_selection_across_edits", "selected_symbol_owners_survive_population_compaction",
         "saved_selection_round_trips", "elf_archive_edit_selects_the_live_weak_provider",
         "weak_provider_transition_matches_fresh_relocation"], ["both members return after retirement",
         "retired pointer is rewritten", "a surviving provider follows a discarded owner",
         "demand in dead code extracts the member and the weak observer keeps its definition live"]),
        ("bald-elf-replace-spans", "--tests", ["exclusive_entries_cannot_share_a_byte_with_another_owner"],
         ["both owners claim the last address"]),
        ("bald-elf-replace-state", "--tests", ["published_membership_recovers_exactly_the_selected_owners"],
         ["authoritative empty ledger survives publication"]),
        ("bald-elf-replace-resolve", "--lib", ["symbol_bindings_reach_the_serialized_pointer"],
         ["replaced definition overrides stale address"]),
        ("bald-elf-replace-symtab", "--lib", ["live_owners_publish_the_winning_body_and_pin"],
         ["a pinned global moves to another output section"]),
        ("bald-elf-replace-elf", "--lib", ["file_copy_range_admission_agrees_with_wide_endpoints",
         "file_copy_preserves_every_still_needed_source_byte"], ["wrapped file range rejected",
         "a source in the gap between destinations stays mapped", "the last source byte meets the second destination"]),
        ("bald-elf-replace-elf", "--tests", ["structural_copies_" + case for case in ("exchange_ranges",
         "read_truncated_sources", "grow_the_file", "restore_overwritten_identity")],
         ["two ranges exchange distinct bytes", "truncation removes a needed source",
          "old bytes reach a grown destination", "later identity restores an overwritten byte"]),
        ("bald-elf-replace-first", "--lib", ["reserved_table_bytes_have_an_exclusive_file_backed_placement"],
         ["touching allocated neighbor permits growth", "file-only alias occupies the growth tail",
          "same-start section extends into the reservation", "extended section count occupies no file bytes"]),
        ("bald-elf-replace-eh", "--lib", ["moving_record_fixture_has_the_expected_layout",
         "moving_unwind_records_preserves_their_encoded_targets",
         "compacted_cie_pointer_reaches_its_owner_or_declines", "narrow_record_keeps_its_pc_or_declines_movement",
         "header_displacements_reach_all_three_elf64_targets_or_decline"] +
         ["rebuilt_header_keeps_" + case for case in ("neither", "one", "both")] +
         ["collecting_unwind_records_keeps_" + case for case in ("neither", "first", "second", "both")],
         ["signed move preserves absent LSDA", "unsigned move retains three live pointers",
          "LSDA would become the null sentinel", "second live FDE moves into retired first record",
          "both live functions share one emitted CIE", "last dead function drops the CIE",
          "retiring the second function preserves the first", "maximum CIE back-reference remains representable",
          "first-use placement puts a previously reachable CIE out of range",
          "rebuilt header reverses record order by function address", "equal function addresses retain both FDEs",
          "rebuilt header retains only the first record", "rebuilt header retains only the second record",
          "empty rebuilt header still points to the frame section",
          "moved PC uses the minimum signed halfword", "unsigned halfword movement exceeds its field by one",
          "table encodes the minimum signed displacement", "frame pointer field crosses the ELF64 address limit"]),
        ("bald-elf-replace-unwind", "--lib", ["rewritten_unwind_table_matches_fresh_rows",
         "indexed_fdes_have_the_fixture_layout",
         "indexed_fde_retirement_matches_filtering_the_live_functions"], ["same function PC now finds its new FDE",
         "both FDEs for a common PC retire"]),
        ("bald-elf-replace-reloc", "--tests", ["raw_static_section_" + k for k in ("pc32", "plt32", "64")],
         ["second symbol supplies written byte", "maximal offset rejected"]),
    ]:
        verify_policy_harnesses(harnesses, covers, package=crate, target=target,
                                extra_args=("--no-assertion-reach-checks",))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linker", type=Path)
    parser.add_argument("--benchmark-against", type=Path)
    parser.add_argument("--commit-crash", action="store_true", help="also interrupt real commits (requires bald-env/test-hooks)")
    parser.add_argument("--proofs", action="store_true", help="also check the Kani and SMT obligations")
    parser.add_argument("--graph-histories", action="store_true", help="also check every edit edge in a four-bit ELF input graph")
    parser.add_argument("--benchmark-layout", choices=("direct", "archive", "debug-strings"), default="direct")
    parser.add_argument("--calibrate", nargs="?", type=int, const=0, dest="calibration_pairs", metavar="PAIRS",
                        help="measure baseline repeatability first (default: as many pairs as the comparison)")
    parser.add_argument("--benchmark-default-threads", action="store_true", help="time the default worker policy")
    parser.add_argument("--benchmark-driver", choices=("ld.bfd", "ld.lld"), default="ld.bfd")
    parser.add_argument("--pairs", type=int, default=40)
    parser.add_argument("--other-objects", type=int, default=120)
    args = parser.parse_args()
    if args.calibration_pairs is not None and args.calibration_pairs < 0:
        parser.error("calibration pair count must be nonnegative")
    if args.pairs < 1 or args.other_objects < 0:
        parser.error("pairs must be positive and other-objects must be nonnegative")
    binary = args.linker.resolve(strict=True)
    if args.proofs:
        proofs()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for flavor in ("ld.bfd", "ld.lld"):
            driver = root / flavor
            driver.symlink_to(binary)
            work = root / ("moved-debug-strings-" + flavor)
            work.mkdir()
            moved_archive_debug_strings(work, driver)
            for layout in ("same-object", "separate-objects", "archive", "archive-staging", "archive-cold-live", "changed-archive", "transferred-member", "dead-demand", "weak-archive", "weak-cold-empty", "two-archives", "interleaved", "standalone"):
                work = root / (flavor + "-" + layout)
                work.mkdir()
                if layout == "standalone":
                    standalone(work, driver)
                elif layout == "transferred-member":
                    transferred_member(work, driver)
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
            work = root / ("first-codegen-unit-" + flavor)
            work.mkdir()
            first_codegen_unit(work, root / flavor)
            for fault in ["missing", "damaged", "replayed", "quiet-missing"] + (["commit-crash"] if args.commit_crash else []):
                work = root / f"{flavor}-ledger-{fault}"
                work.mkdir()
                weak_archive(work, root / flavor, False, fault)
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
        if args.graph_histories:
            images = sum(graph_histories(root, root / flavor) for flavor in ("ld.bfd", "ld.lld"))
            print(f"Verified {images} graph images across both drivers and every directed one-edge edit.", flush=True)
        work = root / "lazy-chain"
        work.mkdir()
        lazy_chain(work, root / "ld.lld")
    print("Verified ten archive debug-string images across eight structural edits. Verified 114 GC images with 82 structural patches, two null archive edits and two failed state writes recovered by full links, 46 archive-order images with 31 structural patches, a duplicate-definition error and a backward-demand control. Verified eight images across additions and removals of the first codegen unit, plus 40 images across eight archive-ledger fault recoveries.", flush=True)
    if args.commit_crash:
        print("Verified ten images across two interrupted archive-ledger commits.", flush=True)
    if args.benchmark_against:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            drivers = []
            for name, path in (("baseline", args.benchmark_against), ("candidate", binary)):
                (root / name).mkdir()
                driver = root / name / args.benchmark_driver
                driver.symlink_to(path.resolve(strict=True))
                drivers.append(driver)
            benchmark(root, *drivers, args.pairs, args.other_objects, args.benchmark_layout, args.calibration_pairs,
                      args.benchmark_default_threads)


if __name__ == "__main__":
    main()
