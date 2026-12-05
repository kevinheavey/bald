"""Verify how GNU-style ELF option order controls undefined-symbol diagnostics."""

import argparse
from collections import deque
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


# None leaves that source of references alone. True requests an error.
MODES = {
    "report-all": (True, True),
    "ignore-all": (False, False),
    "ignore-in-object-files": (False, True),
    "ignore-in-shared-libs": (True, False),
}
OPTIONS = {
    **{("--unresolved-symbols=" + mode,): effect for mode, effect in MODES.items()},
    **{("--unresolved-symbols", mode): effect for mode, effect in MODES.items()},
    ("-z", "defs"): (True, None),
    ("--no-undefined",): (True, None),
    ("-z", "undefs"): (False, None),
    ("--allow-shlib-undefined",): (None, False),
    ("--no-allow-shlib-undefined",): (None, True),
}


def replace(previous, effect):
    return tuple(old if new is None else new for old, new in zip(previous, effect))


def sequences():
    # Reach every abstract prefix, then submit every spelling as its next option.
    default = (None, None)
    prefixes = {default: ()}
    pending = deque([default])
    while pending:
        before = pending.popleft()
        for flags, effect in OPTIONS.items():
            after = replace(before, effect)
            if after not in prefixes:
                prefixes[after] = prefixes[before] + flags
                pending.append(after)
    require(len(prefixes) == 9, "incomplete policy prefix coverage")
    yield (), default
    for before, prefix in prefixes.items():
        for flags, effect in OPTIONS.items():
            yield prefix + flags, replace(before, effect)


def gnu_output_sequences():
    # GNU -shared changes the default for each still-unspecified policy, even when
    # a later mode option produces an executable. Explicit settings survive.
    modes = {("-shared",): "shared", ("-pie",): "pie", ("-no-pie",): "executable"}
    effects = {flags: effect for flags, effect in OPTIONS.items()
               if flags[0] != "--unresolved-symbols" and flags != ("--no-undefined",)}
    start = ("executable", False, (None, None))
    prefixes = {start: ()}
    pending = deque([start])
    yield (), start
    while pending:
        before = pending.popleft()
        kind, saw_shared, policy = before
        for flags in (*modes, *effects):
            if flags in modes:
                after = (modes[flags], saw_shared or modes[flags] == "shared", policy)
            else:
                after = (kind, saw_shared, replace(policy, effects[flags]))
            sequence = prefixes[before] + flags
            yield sequence, after
            if after not in prefixes:
                prefixes[after] = sequence
                pending.append(after)
    require(len(prefixes) == 45, "incomplete GNU mode and policy coverage")


def fixtures(work, gnu):
    for name, asm in {
        "entry": ".text\n.globl _start\n_start: ret",
        "object": ".data\n.globl object_reference\nobject_reference: .quad missing_object",
        "library": ".data\n.globl library_reference\nlibrary_reference: .quad missing_library",
    }.items():
        (work / (name + ".o")).write_bytes(assemble(work, asm + '\n.section .note.GNU-stack,"",@progbits\n'))
    subprocess.run([gnu, "-shared", "-soname", "libmissing.so", "-o", "libmissing.so", "library.o"],
                   cwd=work, check=True)
    for filename, symbol in (("object.o", "missing_object"), ("libmissing.so", "missing_library")):
        elf = Elf((work / filename).read_bytes())
        table = section(elf, ".symtab" if filename == "object.o" else ".dynsym")
        require(any(s["name"] == symbol and s["shndx"] == 0 and s["bind"] == 1 for s in elf.symbols(table)),
                f"{filename} lacks a strong reference to {symbol}")


def check_link(work, driver, flags, kind, library, reject):
    output = work / "image"
    output.unlink(missing_ok=True)
    name = "missing_library" if library else "missing_object"
    args = [*driver, *flags, "--no-as-needed", "entry.o",
            "libmissing.so" if library else "object.o", "-o", output]
    result = subprocess.run(args, cwd=work, capture_output=True, text=True, env={"LC_ALL": "C"}, timeout=10)
    if kind == "partial" and library:
        require(result.returncode > 0 and "libmissing.so" in result.stderr and not output.exists(),
                f"expected incompatible DSO in -r: {result.stderr}")
        return
    if reject:
        require(result.returncode > 0 and name in result.stderr and "undefined" in result.stderr and not output.exists(),
                f"expected rejection naming {name}, got {result.returncode}, {result.stderr!r}")
        return
    require(result.returncode == 0 and name not in result.stderr, result.stderr)
    elf = Elf(output.read_bytes())
    require(elf.machine == 62 and elf.type == {"partial": 1, "executable": 2, "shared": 3, "pie": 3}[kind], "wrong ELF output kind")
    if kind == "partial":
        syms = elf.symbols(section(elf, ".symtab"))
        undefined = next(i for i, sym in enumerate(syms) if sym["name"] == name and sym["shndx"] == 0)
        rel = section(elf, ".rela.data")
        require(any(elf.u("QQq", off)[1] >> 32 == undefined
                    for off in range(rel["offset"], rel["offset"] + rel["size"], rel["entsize"])),
                "partial link lost the unresolved relocation")
    if elf.type == 3:
        dyn = section(elf, ".dynamic")
        tags = (elf.u("qQ", i) for i in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]))
        pie = any(tag == 0x6ffffffb and value & 0x08000000 for tag, value in tags)  # DT_FLAGS_1 / DF_1_PIE
        require(pie == (kind == "pie"), f"wrong DF_1_PIE for {kind}")
    if library:
        dyn = section(elf, ".dynamic")
        strings = elf.sections[dyn["link"]]
        entries = (elf.u("qQ", i) for i in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]))
        require(any(tag == 1 and elf.cstr(strings["offset"] + value) == "libmissing.so" for tag, value in entries),
                "accepted link dropped the DSO with the unresolved reference")
    else:
        require(any(s["name"] == "object_reference" and s["shndx"] for s in elf.symbols(section(elf, ".symtab"))),
                "accepted link omitted the referring object")


def mode_policy_cases(work, drivers):
    # One representative of each independent (object, DSO) policy, both
    # before and after the mode options. Partial links preserve unresolved objects.
    policies = {}
    for flags, pair in sequences():
        policies.setdefault(pair, flags)
    checked = 0
    for name, pair in drivers.items():
        lld = name == "ld.lld"
        modes = [(("-pie",), "pie"), (("-r",), "partial"), (("-no-pie", "-r"), "partial"),
                 (("-shared", "-no-pie"), "shared" if lld else "executable"),
                 (("-r", "-no-pie"), "partial" if lld else "executable")]
        for (flags, kind), (policy, controls), library, before in product(
                modes, policies.items(), (False, True), (False, True)):
            sequence = controls + flags if before else flags + controls
            # After GNU -r -no-pie the canceled -r still selects archive search.
            # Reset it for the DSO fixture and use a header-covering script for
            # GNU's residual nonpaged layout (otherwise the PHDR can be uncovered).
            if not lld and flags == ("-r", "-no-pie") and library:
                sequence += ("-Bdynamic", "-T", "mode.ld")
            ignore_default = "-shared" in flags
            action = policy[int(library)]
            reject = kind != "partial" and (not ignore_default if action is None else action)
            for driver in pair:
                try:
                    check_link(work, driver, sequence, kind, library, reject)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {sequence}, {kind}, library={library}: {exc}") from exc
                checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="skip Kani and the build, and check this bald-elf binary")
    supplied = parser.parse_args().linker
    references = {name: shutil.which(name) for name in ("ld.bfd", "ld.lld")}
    require(all(references.values()), "GNU ld.bfd and LLVM ld.lld must both be on PATH")
    if supplied is None:
        verify_policy_harnesses(("unresolved_policy_base", "unresolved_policy_step", "gnu_unresolved_after_output_mode_changes",
                                 "elf_unresolved_for_resolved_mode"),
                                ("executable after shared with object-only reporting",))
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-cli-unresolved-") as tmp:
        work = Path(tmp)
        fixtures(work, references["ld.bfd"])
        (work / "mode.ld").write_text(
            "PHDRS { header PT_PHDR PHDRS; load PT_LOAD FILEHDR PHDRS; dynamic PT_DYNAMIC; } "
            "SECTIONS { . = 0x400000 + SIZEOF_HEADERS; .text : { *(.text*) } :load "
            ".data : { *(.data*) } .dynamic : { *(.dynamic) } :load :dynamic }")

        drivers = {}
        for name, reference in references.items():
            link = work / name
            link.symlink_to(linker)
            drivers[name] = ([link, "--no-incremental", "--no-fork", "--threads=1"], [reference])
        checked = 0
        for (flags, policy), shared, library in product(sequences(), (False, True), (False, True)):
            action = policy[int(library)]
            reject = not shared if action is None else action
            flags = (*flags, "-shared") if shared else flags
            for driver in (*drivers["ld.bfd"], *drivers["ld.lld"]):
                try:
                    check_link(work, driver, flags, "shared" if shared else "executable", library, reject)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {flags}, shared={shared}, library={library}: {exc}") from exc
                checked += 1
        for (flags, (kind, saw_shared, policy)), library in product(gnu_output_sequences(), (False, True)):
            action = policy[int(library)]
            for driver in drivers["ld.bfd"]:
                try:
                    check_link(work, driver, flags, kind, library, not saw_shared if action is None else action)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {flags}, kind={kind}, library={library}: {exc}") from exc
                checked += 1
        checked += mode_policy_cases(work, drivers)
        print(f"Verified {checked} links across Bald's two personalities, GNU ld and LLD.")


if __name__ == "__main__":
    main()
