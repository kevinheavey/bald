"""Check build-ID selection and the implicit ELF LLD ThinLTO job operand."""
import argparse
from itertools import product
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from static_elf_verification import assemble, build_linker, require, verify_policy_harnesses


def outcome(work, driver, options):
    image = work / "result"
    image.unlink(missing_ok=True)
    p = subprocess.run([*driver, "-o", image, *options, work / "entry.o"],
                       capture_output=True, text=True, timeout=10)
    if p.returncode:
        require(p.returncode > 0 and not image.exists(), (driver, options, p.stderr))
        for diagnostic in ("--thinlto-jobs: invalid job count: 0x2", "unknown --build-id style: bad"):
            if diagnostic in p.stderr:
                return "error", diagnostic
        raise ValueError((driver, options, p.stderr))
    elf = Elf(image.read_bytes())
    notes = [s for s in elf.sections if s["name"] == ".note.gnu.build-id"]
    require(len(notes) <= 1, (driver, options, notes))
    descriptor = None
    if notes:
        note = notes[0]
        data = elf.body(note)
        namesz, descsz, kind = struct.unpack_from("<III", data)
        require((namesz, kind, data[12:16]) == (4, 3, b"GNU\0") and len(data) >= 16 + descsz,
                (driver, options, data))
        descriptor = data[16:16 + descsz]
        if options[-1] == "--build-id":
            descriptor = len(descriptor)  # The hashed ELF images have different contents.
    if "warning" in p.stderr.lower():
        require("unrecognized --build-id style ignored" in p.stderr, (driver, options, p.stderr))
        return "warning", descriptor
    return "ok", descriptor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run the native comparisons with this bald-elf binary")
    args = parser.parse_args()
    if args.linker:
        linker = args.linker.resolve(strict=True)
    else:
        verify_policy_harnesses(
            ("build_id_replacement", "build_id_hex_replacement", "build_id_uuid_replacement"),
            ("UUID descriptor selected", "entropy failure reported"), package="bald-args-build-id",
            extra_args=("-Z", "stubbing"))
        verify_policy_harnesses(("thread_selection_and_thinlto_override",),
                                ("explicit ThinLTO jobs override the spelling",), package="bald-args-spelling")
        linker = build_linker()
    with tempfile.TemporaryDirectory(prefix="bald-selections-") as directory:
        work = Path(directory)
        (work / "entry.o").write_bytes(assemble(work, '.text\n.globl _start\n_start: ret\n.section .note.GNU-stack,"",@progbits\n'))

        def bald(name):
            path = work / name
            path.symlink_to(linker)
            return [path, "--no-fork", "--no-incremental", "--threads=1"]

        for name in ["ld.bfd", "ld.lld"]:
            ref = shutil.which(name)
            require(ref, f"{name} must be on PATH")
            driver = bald(name)
            options = ("--build-id=bad", "--build-id=0x12345678", "--build-id=none", "--build-id")
            cases = list(product(options, repeat=2))
            if name == "ld.lld":
                cases.extend([("--threads=0x2",), ("--threads=0x2", "--thinlto-jobs=3"),
                              ("--thinlto-jobs=3", "--threads=0x2"), ("--threads=0x2", "--threads=2"),
                              ("--threads=2", "--threads=0x2")])
            for flags in cases:
                expected = outcome(work, [ref], flags)
                actual = outcome(work, driver, flags)
                require(actual == expected, (name, flags, expected, actual))
        native = bald("bald-elf")
        for disable in ("--no-build-id", "--build-id=none"):
            require(outcome(work, native, ("--build-id=bad", disable)) == ("ok", None), disable)
    print("Verified 37 paired reference links and two native build-ID regressions.")


if __name__ == "__main__":
    main()
