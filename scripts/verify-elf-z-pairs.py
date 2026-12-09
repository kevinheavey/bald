"""Check ELF -z precedence through x86-64 COPY, dynamic relocation, weak binding and section retention."""

import argparse
from itertools import permutations, product
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from elf_facts import Elf
from reference_lld import reference_lld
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


def interaction_fixtures(work):
    root = """.text
.globl _start
.weak opt_weak
_start:
lea __start_items(%rip),%rax
lea anchor(%rip),%rax
lea ptr(%rip),%rax
mov opt_weak@GOTPCREL(%rip),%rax
ret
.section items,"a",@progbits
.globl anchor
anchor: .byte 17
.data
ptr: .quad _start+3
"""
    stack = '\n.section .note.GNU-stack,"",@progbits\n'
    (work / "root.o").write_bytes(assemble(work, root + stack))
    (work / "extra.o").write_bytes(assemble(work, '.section items,"a",@progbits\n.byte 34' + stack))


def check_policy_image(path, rela, weak, gc):
    elf = Elf(path.read_bytes())
    require((elf.is64, elf.machine, elf.type) == (True, 62, 3), "expected x86-64 PIE")
    sections = {s["name"]: s for s in elf.sections}
    require(elf.body(sections["items"]) == (b"\x11" if gc else b"\x11\x22"), "wrong start/stop retention")
    syms = {s["name"]: s for s in elf.symbols(sections[".symtab"])}
    dynamic = elf.symbols(sections[".dynsym"])
    imports = [i for i, symbol in enumerate(dynamic) if symbol["name"] == "opt_weak"]
    require(len(imports) == int(weak), ("weak imports", imports))
    if weak:
        require(dynamic[imports[0]]["bind"] == 2 and dynamic[imports[0]]["shndx"] == 0, "expected weak import")

    tables = [s for s in elf.sections if s["name"] in (".rel.dyn", ".rela.dyn")]
    require([s["name"] for s in tables] == [".rela.dyn" if rela else ".rel.dyn"], "unexpected relocation tables")
    section, = tables
    require((section["type"], section["entsize"]) == ((4, 24) if rela else (9, 16)), "wrong relocation format")
    records = list(struct.iter_unpack("<QQq" if rela else "<QQ", elf.body(section)))
    # The only dynamic relocations are the local pointer and the optional weak GOT slot.
    expected_info = [8] + ([(imports[0] << 32) | 6] if weak else [])
    require(sorted(r[1] for r in records) == sorted(expected_info), ("dynamic relocations", records))
    relative, = [r for r in records if r[1] == 8]
    pointer = syms["ptr"]
    require(relative[0] == pointer["value"], "relative relocation is on the wrong pointer")
    host = elf.sections[pointer["shndx"]]
    addend = relative[2] if rela else elf.u("Q", host["offset"] + pointer["value"] - host["addr"])[0]
    require(addend == syms["_start"]["value"] + 3, "wrong explicit or implicit addend")


def check_interactions(work, driver, reference):
    pairs = (("rel", "rela"), ("nodynamic-undefined-weak", "dynamic-undefined-weak"), ("nostart-stop-gc", "start-stop-gc"))
    count = 0
    for choices in product((False, True), repeat=3):
        rela, weak, gc = choices
        for order in permutations(range(3)):
            for override in (False, True):
                earlier = [word for i in order for word in ("-z", pairs[i][not choices[i]])] if override else []
                final = ["-z" + pairs[i][choices[i]] for i in order]
                image = work / "image"
                image.unlink(missing_ok=True)
                run = subprocess.run([*driver, "-pie", "--gc-sections", *earlier, "root.o", "extra.o", *final,
                                      "-o", image], cwd=work, capture_output=True, text=True, timeout=10)
                try:
                    if not reference and not rela:
                        message = "-z rel is not implemented for X86_64: bald writes its dynamic relocations as RELA"
                        require(run.returncode > 0 and run.stderr.splitlines() == ["bald: error[unsupported-feature]: " + message] and not image.exists(),
                                (run.returncode, run.stderr))
                    else:
                        require(run.returncode == 0 and not run.stderr, run.stderr)
                        check_policy_image(image, rela, weak, gc)
                except (ValueError, KeyError) as exc:
                    raise RuntimeError((driver, earlier, final, exc)) from exc
                count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="check complete links only, using this bald-elf binary")
    supplied = parser.parse_args().linker
    references = {"ld.lld": reference_lld("ld.lld"), "ld.bfd": shutil.which("ld.bfd")}
    require(references["ld.bfd"], "ld.bfd must be on PATH")
    if supplied is None:
        verify_policy_harnesses(("lld_z_pair_defaults", "lld_z_pair_transition"), (), package="bald-args-values")
        linker = build_linker()
    else:
        linker = supplied.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="bald-z-pairs-") as directory:
        work = Path(directory)
        fixtures(work, references["ld.lld"])
        interaction_fixtures(work)
        total = 0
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
                if not gnu:
                    total += check_interactions(work, driver, driver[0] == reference)
    print(f"Verified 14 LLD-mode COPY links, 2 GNU spelling checks and {total} interacting ELF policy links.")


if __name__ == "__main__":
    main()
