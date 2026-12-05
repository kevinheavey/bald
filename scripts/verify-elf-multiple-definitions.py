"""Verify duplicate-definition policy and execute the selected x86-64 definition on Bald and LLD."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from static_elf_verification import assemble, build_linker, require, verify_policy_harnesses


ALLOW = "--allow-multiple-definition"
DENY = "--no-allow-multiple-definition"
MULDEFS = "muldefs"


def fixtures(work):
    entry = ".globl _start\n_start: call selected\nmov %eax,%edi\nmov $60,%eax\nsyscall\n"
    (work / "entry.o").write_bytes(assemble(work, entry))
    for name, value in (("a", 17), ("b", 43)):
        for binding in ("weak", "globl"):
            source = f".{binding} selected\n.type selected,@function\nselected: mov ${value},%eax\nret\n"
            (work / f"{name}-{binding}.o").write_bytes(assemble(work, source))


def check(work, driver, options, providers):
    # Distribute the flags around the providers. The policy applies to the entire link.
    inputs = [name + "-" + binding + ".o" for name, binding in providers]
    args = ["entry.o"]
    for position in range(3):
        if position < len(options):
            option = options[position]
            args.extend(("-z", MULDEFS) if option == MULDEFS else (option,))
        if position < 2:
            args.append(inputs[position])
    image = work / "image"
    image.unlink(missing_ok=True)
    result = subprocess.run([*driver, *args, "-o", image], cwd=work, text=True, capture_output=True, timeout=10)
    allowed = MULDEFS in options or next((f for f in reversed(options) if f in (ALLOW, DENY)), None) == ALLOW
    strong = [name for name, binding in providers if binding == "globl"]
    context = f"{driver[0]} {args}"
    if len(strong) == 2 and not allowed:
        require(result.returncode > 0 and "duplicate symbol: selected" in result.stderr
                and all(name in result.stderr for name in inputs) and not image.exists(),
                f"{context}: expected a duplicate diagnostic naming both objects, got {result.stderr}")
        return
    require(result.returncode == 0 and not result.stderr, f"{context}: {result.stderr}")
    winner = strong[0] if strong else providers[0][0]
    status = subprocess.run([image], cwd=work, timeout=5).returncode
    require(status == {"a": 17, "b": 43}[winner], f"{context}: expected {winner}, got exit status {status}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run just the complete links with this bald-elf binary")
    supplied = parser.parse_args().linker
    reference = shutil.which("ld.lld")
    require(reference, "ld.lld must be on PATH")
    if supplied is None:
        verify_policy_harnesses(("multiple_definition_defaults", "multiple_definition_transition"), (),
                                package="bald-args-common")
        verify_policy_harnesses(("ordinary_binding_base", "ordinary_binding_step"), (),
                                package="bald-resolve-shards", target="--lib")
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-multiple-definitions-") as directory:
        work = Path(directory)
        fixtures(work)
        bald = work / "ld.lld"
        bald.symlink_to(linker)
        count = 0
        for driver in ([bald, "--no-fork", "--threads=1", "--no-incremental"], [reference]):
            for length in range(4):
                for options in product((ALLOW, DENY, MULDEFS), repeat=length):
                    for bindings in product(("weak", "globl"), repeat=2):
                        providers = list(zip(("a", "b"), bindings))
                        for order in (providers, providers[::-1]):
                            check(work, driver, options, order)
                            count += 1
    print(f"Verified {count} complete links across Bald and LLVM LLD.")


if __name__ == "__main__":
    main()
