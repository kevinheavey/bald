"""Check ELF entry selection, build IDs and the implicit LLD ThinLTO job operand."""
import argparse
from itertools import product
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from reference_lld import reference_lld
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


def script_entry_survey(work, driver, reference, lld):
    names = ("_start", "start", "from_script", "early", "late")
    code = ".text\n.space 16\n" + "".join(f".globl {name}\n{name}: ret\n" for name in names)
    obj = work / "entries.o"
    obj.write_bytes(assemble(work, code + '.section .note.GNU-stack,"",@progbits\n'))
    image = work / "selected-entry"

    def selected(command, flags):
        image.unlink(missing_ok=True)
        result = subprocess.run([*command, *flags, obj, "-o", image], cwd=work, capture_output=True, timeout=10)
        require(result.returncode == 0 and not result.stderr and not result.stdout, (command, flags, result.stderr))
        elf = Elf(image.read_bytes())
        table = next(section for section in elf.sections if section["name"] == ".symtab")
        entries = {sym["value"]: sym["name"] for sym in elf.symbols(table) if sym["name"] in names}
        require(elf.type == 2 and len(entries) == len(names), (command, flags, entries))
        return entries.get(elf.entry)

    checked = 0
    for script_entry, layout in product((False, True), repeat=2):
        script = work / "entry.ld"
        script.write_text(("ENTRY(from_script)\n" if script_entry else "")
                          + ("SECTIONS { . = 0x401000; .text : { *(.text) } }\n" if layout else ""))
        script_flags = ["-T", script] if script_entry or layout else []
        default = "from_script" if script_entry else "start" if layout and not lld else "_start"
        cases = [(script_flags, default)]
        for option in (["-e", "late"], ["-elate"], ["--entry", "late"], ["--entry=late"],
                       ["-entry", "late"], ["-entry=late"]):
            cases.append((["-e", "early", *option, *script_flags], "late"))
            cases.append(([*script_flags, *option, "--entry=early"], "early"))
        for flags, expected in cases:
            for command in ([reference], driver):
                actual = selected(command, flags)
                require(actual == expected, (command, flags, expected, actual))
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="run the native comparisons with this bald-elf binary")
    args = parser.parse_args()
    if args.linker:
        linker = args.linker.resolve(strict=True)
    else:
        verify_policy_harnesses(("explicit_elf_entry_overrides_script_entry_and_script_defaults",
                                 "elf_script_entry_preserves_symbol_bytes"),
                                ("explicit && has_script_entry && replaces_sections",
                                 "!explicit && !has_script_entry && replaces_sections && !lld",
                                 "state.common.entry_native.is_some()"), extra_args=("-Z", "stubbing"))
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

        entries = 0
        for name in ["ld.bfd", "ld.lld"]:
            ref = reference_lld(name) if name == "ld.lld" else shutil.which(name)
            require(ref, f"{name} must be on PATH")
            driver = bald(name)
            entries += script_entry_survey(work, driver, ref, name == "ld.lld")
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
    print(f"Verified {entries} paired entry selections, 37 paired build-ID or job selections and two native regressions.")


if __name__ == "__main__":
    main()
