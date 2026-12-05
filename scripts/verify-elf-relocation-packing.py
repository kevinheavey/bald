"""Check LLD relocation packing precedence in the argument handlers and in ELF shared objects."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, verify_policy_harnesses


FORMATS = ("none", "android", "relr", "android+relr", "unknown")
SWITCHES = ("pack-relative-relocs", "nopack-relative-relocs")


def check(work, driver, options, separate=False):
    image = work / "output.so"
    image.unlink(missing_ok=True)
    flags = []
    for option in options:
        if option in SWITCHES:
            flags.extend(("-z", option))
        elif separate:
            flags.extend(("--pack-dyn-relocs", option))
        else:
            flags.append("--pack-dyn-relocs=" + option)
    result = subprocess.run([*driver, "-shared", "pointers.o", *flags, "-o", image], cwd=work,
                            capture_output=True, text=True, timeout=10)
    mode = next((o for o in reversed(options) if o in FORMATS), "none")
    switch = next((o for o in reversed(options) if o in SWITCHES), None)
    if switch == "pack-relative-relocs":
        mode = "relr"
    if mode == "unknown":
        diagnostic = "unknown --pack-dyn-relocs format: unknown"
        require(result.returncode > 0 and diagnostic in result.stderr and not image.exists(),
                f"expected rejection of selected format: {result.stderr}")
        return
    require(result.returncode == 0 and not result.stderr, result.stderr)
    elf = Elf(image.read_bytes())
    dynamic = next(s for s in elf.sections if s["type"] == 6)
    tags = dict(struct.iter_unpack("<qQ", elf.body(dynamic)))
    # The local pointer needs a relative relocation; the preemptible one needs a symbol.
    relr, android = "relr" in mode, "android" in mode
    for address, size, expected in ((36, 35, relr), (0x60000011, 0x60000012, android), (7, 8, not android)):
        require((address in tags, tags.get(size, 0) > 0) == (expected, expected),
                f"unexpected relocation tags for {mode}: {tags}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="exercise complete links only, using this bald-elf binary")
    supplied = parser.parse_args().linker
    reference = shutil.which("ld.lld")
    require(reference, "ld.lld must be on PATH")
    if supplied is None:
        verify_policy_harnesses(("lld_relocation_packing_defaults", "lld_relocation_packing_transition"),
                                (), package="bald-args-values")
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-relocation-packing-") as directory:
        work = Path(directory)
        (work / "pointers.o").write_bytes(assemble(work, ".data\n.p2align 3\np: .quad p\n.quad external\n"))
        bald = work / "ld.lld"
        bald.symlink_to(linker)
        cases = [options for n in range(4) for options in product(FORMATS + SWITCHES, repeat=n)]
        spellings = [(opts, separate) for opts in cases
                     for separate in ([False, True] if any(o in FORMATS for o in opts) else [False])]
        for driver in ([bald, "--no-fork", "--threads=1", "--no-incremental"], [reference]):
            for options, separate in spellings:
                try:
                    check(work, driver, options, separate)
                except Exception as exc:
                    raise RuntimeError(f"{driver[0]} {options} (separate={separate}): {exc}") from exc
            image = work / "missing.so"
            result = subprocess.run([*driver, "-shared", "pointers.o", "-o", image, "-z", "pack-relative-relocs",
                                     "--pack-dyn-relocs"], cwd=work, capture_output=True, text=True, timeout=10)
            require(result.returncode > 0 and "argument" in result.stderr and "--pack-dyn-relocs" in result.stderr
                    and not image.exists(), f"expected missing operand diagnostic: {result.stderr}")
    print(f"Verified {len(cases)} option sequences and missing-operand handling "
          f"({len(spellings) + 1} links per driver).")


if __name__ == "__main__":
    main()
