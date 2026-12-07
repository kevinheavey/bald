"""Verify ELF section address precedence and compare emitted section VMAs with GNU ld and LLD."""

import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, section, verify_policy_harnesses


BASE = {".text": 0x401000, ".data": 0x501000, ".bss": 0x601000, ".extra": 0x701000}
SHORT = {".text": "-Ttext", ".data": "-Tdata", ".bss": "-Tbss"}


def option(name, short, value, joined):
    flag = SHORT[name] if short else "--section-start"
    operand = value if short else f"{name}={value}"
    return [f"{flag}={operand}"] if joined else [flag, operand]


def cases():
    yield []
    for first, second in product(SHORT, repeat=2):
        for short1, valid1, short2, valid2 in product((False, True), repeat=4):
            v1 = hex(BASE[first] + 0x1000) if valid1 else "broken"
            v2 = hex(BASE[second] + 0x2000) if valid2 else "badvalue"
            yield option(first, short1, v1, True) + option(second, short2, v2, False)
    yield ["-Tbss=broken", "-Tdata=badvalue", "-Tbss=0x603000"]
    yield ["-Ttext=broken", "-Tdata=badvalue", "-Tdata=0x503000", "-Ttext=0x403000"]
    yield ["--section-start=.extra=broken", "--section-start=.extra=0x703000"]
    yield ["-Ttext=0x403000", "--section-start=.extra=0x703000"]


def outcome(work, driver, flags, operands=("broken", "badvalue")):
    image = work / "image"
    image.unlink(missing_ok=True)
    result = subprocess.run([*driver, "-o", image, "entry.o", *flags], cwd=work,
                            capture_output=True, text=True, timeout=10)
    if result.returncode:
        require(result.returncode > 0 and not image.exists(), (driver, flags, result))
        for line in result.stderr.splitlines():
            for value in operands:
                if value in line:
                    return value
        raise ValueError(f"{driver} {flags}: unexpected diagnostic: {result.stderr}")
    elf = Elf(image.read_bytes())
    return tuple(section(elf, name)["addr"] for name in BASE)


def information(work, driver, flags):
    image = work / "image"
    image.unlink(missing_ok=True)
    proc = subprocess.run([*driver, "-o", image, *flags], cwd=work, capture_output=True, text=True, timeout=10)
    require(not image.exists() and proc.returncode in (0, 1), (driver, flags, proc))
    if proc.returncode:
        require("broken" in proc.stderr, (driver, flags, proc.stderr))
    output = proc.stdout.lower()
    require("lld" in output, (driver, flags, proc.stdout))
    return proc.returncode, "usage:" in output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run the reference comparisons using this bald-elf binary")
    args = parser.parse_args()
    if args.linker is None:
        verify_policy_harnesses(
            ("section_start_text_precedence", "section_start_data_precedence",
             "section_start_bss_precedence", "section_start_error_replacement"),
            ("LLD short overrides a later named address", "a later short repairs its own invalid address",
             "a different section still has an invalid address"),
        )
        verify_policy_harnesses(
            ("section_address_hex_limit",), ("GNU saturates a negative overflowing magnitude",),
            package="bald-args-values",
        )
        linker = build_linker()
    else:
        linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-section-starts-") as directory:
        work = Path(directory)
        (work / "entry.o").write_bytes(assemble(work, """
.text
.globl _start
_start: ret
.data
.byte 1
.bss
.space 1
.section .extra,"a",@progbits
.byte 2
.section .note.GNU-stack,"",@progbits
"""))
        baseline = [f"--section-start={name}={hex(addr)}" for name, addr in BASE.items()]
        count = 0
        for program in ("ld.bfd", "ld.lld"):
            reference = shutil.which(program)
            require(reference, f"{program} must be on PATH")
            bald = work / program
            bald.symlink_to(linker)
            driver = [bald, "--no-fork", "--no-incremental", "--threads=1"]
            for flags in cases():
                expected = outcome(work, [reference], baseline + flags)
                actual = outcome(work, driver, baseline + flags)
                require(actual == expected, (program, flags, expected, actual))
                count += 1
            if program == "ld.lld":
                for opts in (["--version"], ["-v"], ["-V"], ["--help"], ["--version", "--help"],
                             ["--help", "--version"], ["-v", "--help"]):
                    for address in ("-Ttext=broken", "--section-start=.text=broken"):
                        for flags in ([address, *opts], [*opts, address]):
                            expected = information(work, [reference], flags)
                            actual = information(work, driver, flags)
                            require(actual == expected, (program, flags, expected, actual))
                            count += 1
            # A partial link exposes the full address range without mapping memory at UINT64_MAX.
            for value in ("ffffffffffffffff", "0ffffffffffffffff", "10000000000000000",
                          "-10000000000000000", "+0x10000000000000001", "10000000000000000g"):
                for short in (True, False):
                    flags = ["-r", *option(".text", short, value, joined=True)]
                    expected = outcome(work, [reference], flags, (value,))
                    actual = outcome(work, driver, flags, (value,))
                    require(actual == expected, (program, flags, expected, actual))
                    count += 1
    print(f"Verified {count} frontend/argument combinations on Bald and the reference linkers "
          f"({2 * count} linker invocations).")


if __name__ == "__main__":
    main()
