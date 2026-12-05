"""Verify how GNU-style ELF option order controls undefined-symbol diagnostics."""

import argparse
from collections import deque
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section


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


def check_link(work, driver, flags, shared, library, reject):
    output = work / "image"
    output.unlink(missing_ok=True)
    name = "missing_library" if library else "missing_object"
    args = [*driver, *flags, *(["-shared"] if shared else []), "--no-as-needed", "entry.o",
            "libmissing.so" if library else "object.o", "-o", output]
    result = subprocess.run(args, cwd=work, capture_output=True, text=True, env={"LC_ALL": "C"}, timeout=10)
    if reject:
        require(result.returncode > 0 and name in result.stderr and "undefined" in result.stderr and not output.exists(),
                f"expected rejection naming {name}, got {result.returncode}, {result.stderr!r}")
        return
    require(result.returncode == 0 and name not in result.stderr, result.stderr)
    elf = Elf(output.read_bytes())
    require(elf.machine == 62 and elf.type == (3 if shared else 2), "wrong ELF output kind")
    if library:
        dyn = section(elf, ".dynamic")
        strings = elf.sections[dyn["link"]]
        entries = (elf.u("qQ", i) for i in range(dyn["offset"], dyn["offset"] + dyn["size"], dyn["entsize"]))
        require(any(tag == 1 and elf.cstr(strings["offset"] + value) == "libmissing.so" for tag, value in entries),
                "accepted link dropped the DSO with the unresolved reference")
    else:
        require(any(s["name"] == "object_reference" and s["shndx"] for s in elf.symbols(section(elf, ".symtab"))),
                "accepted link omitted the referring object")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="skip Kani and the build, and check this bald-elf binary")
    supplied = parser.parse_args().linker
    references = {name: shutil.which(name) for name in ("ld.bfd", "ld.lld")}
    require(all(references.values()), "GNU ld.bfd and LLVM ld.lld must both be on PATH")
    if supplied is None:
        subprocess.run(["cargo", "kani", "--tests", "-p", "bald-args-state",
                        "--harness", "unresolved_policy_base", "--harness", "unresolved_policy_step"],
                       cwd=Path(__file__).resolve().parents[1], check=True)
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-cli-unresolved-") as tmp:
        work = Path(tmp)
        fixtures(work, references["ld.bfd"])
        drivers = []
        for name, reference in references.items():
            link = work / name
            link.symlink_to(linker)
            drivers.extend(([link, "--no-incremental", "--no-fork", "--threads=1"], [reference]))
        checked = 0
        for (flags, policy), shared, library in product(sequences(), (False, True), (False, True)):
            action = policy[int(library)]
            reject = not shared if action is None else action
            for driver in drivers:
                try:
                    check_link(work, driver, flags, shared, library, reject)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {flags}, shared={shared}, library={library}: {exc}") from exc
                checked += 1
        print(f"Verified {checked} links across Bald's two personalities, GNU ld and LLD.")


if __name__ == "__main__":
    main()
