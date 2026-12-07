"""Verify LLD -z flag pairs and exercise the COPY-relocation counterexample in real links."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from static_elf_verification import assemble, build_linker, require, verify_policy_harnesses


def fixtures(work, lld):
    for name, asm in {
        "provider": ".data\n.globl datum\n.type datum,@object\n.size datum,4\ndatum: .long 37",
        "main": ".text\n.globl _start\n_start: mov datum(%rip),%edi\nmov $60,%eax\nsyscall",
    }.items():
        (work / (name + ".o")).write_bytes(assemble(work, asm + '\n.section .note.GNU-stack,"",@progbits\n'))
    subprocess.run([lld, "-shared", "-soname", "libsample.so", "-o", "libsample.so", "provider.o"], cwd=work, check=True)


def check_link(work, driver, keywords, gnu):
    image = work / "image"
    image.unlink(missing_ok=True)
    flags = [arg for keyword in keywords for arg in ("-z", keyword)]
    result = subprocess.run([*driver, "--fatal-warnings", *flags, "--dynamic-linker=/lib64/ld-linux-x86-64.so.2",
                             "-o", image, "main.o", "libsample.so"], cwd=work, env={"LC_ALL": "C"},
                            capture_output=True, text=True, timeout=10)
    if gnu:
        # GNU ignores the LLD-only positive spelling; --fatal-warnings makes that visible.
        require(result.returncode > 0 and "copyreloc" in result.stderr and not image.exists(), result.stderr)
    elif keywords and keywords[-1] == "nocopyreloc":
        require(result.returncode > 0 and "datum" in result.stderr and not image.exists(), result.stderr)
    else:
        require(result.returncode == 0, result.stderr)
        relocations = subprocess.check_output(["readelf", "-rW", image], text=True)
        copies = [line for line in relocations.splitlines() if "R_X86_64_COPY" in line]
        require(len(copies) == 1 and "datum" in copies[0].split(), f"wrong COPY relocation: {copies}")
        status = subprocess.run([image], env={"LD_LIBRARY_PATH": str(work)}, timeout=5).returncode
        require(status == 37, f"Linux returned {status}, expected the provider's value 37")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="check complete links only, using this bald-elf binary")
    supplied = parser.parse_args().linker
    references = {name: shutil.which(name) for name in ("ld.lld", "ld.bfd")}
    require(all(references.values()), "ld.lld and ld.bfd must be on PATH")
    if supplied is None:
        verify_policy_harnesses(("lld_z_pair_defaults", "lld_z_pair_transition"), (), package="bald-args-values")
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-z-pairs-") as directory:
        work = Path(directory)
        fixtures(work, references["ld.lld"])
        for name, reference in references.items():
            bald = work / name
            bald.symlink_to(linker)
            for driver in ([bald, "--no-fork", "--threads=1", "--no-incremental"], [reference]):
                gnu = name == "ld.bfd"
                cases = [("copyreloc",)] if gnu else [
                    seq for size in range(3) for seq in product(("copyreloc", "nocopyreloc"), repeat=size)
                ]
                for keywords in cases:
                    try:
                        check_link(work, driver, keywords, gnu)
                    except Exception as exc:
                        raise RuntimeError(f"{driver[0]} {keywords}: {exc}") from exc
    print("Verified 14 LLD-mode links and 2 GNU-mode spelling checks.")


if __name__ == "__main__":
    main()
