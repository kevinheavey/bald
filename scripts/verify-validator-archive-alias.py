#!/usr/bin/env python3
"""Check both outcomes of an edit that drops a live losing archive definition."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from elf_facts import Elf
from lean_checker import compare
from script_support import load_script
from static_elf_verification import require, section

cycle = load_script("verify-static-gc-cycle.py")


def wrong_alias(work, image):
    # Redirect the actual jmp pick to a real live function, weak. It has
    # a valid FDE, address and independent caller but lost this binding.
    caller = Elf((work / "choose.o").read_bytes())
    symbols = caller.symbols(section(caller, ".symtab"))
    (offset, kind, _, addend), = [r for r in caller.relocations(section(caller, ".rela.text.choose"))
                                  if symbols[r[2]]["name"] == "pick"]
    require((kind, addend) == (4, -4), "expected PLT32 jump to pick")
    elf = Elf(image)
    rows = {s["name"]: s for s in elf.symbols(section(elf, ".symtab"))}
    winner, loser = rows["strong"]["value"], rows["weak"]["value"]
    require(winner == rows["pick"]["value"] != loser, "expected distinct live definitions")
    choose = rows["choose"]
    text = elf.sections[choose["shndx"]]
    address = choose["value"] + offset
    at = text["offset"] + address - text["addr"]
    image[at:at + 4] = (loser - address - 4).to_bytes(4, "little", signed=True)


def replay(work, driver, validator, variant):
    # Removing weak needs both ends of the surviving entry -> strong call
    # to be identifiable. Isolate each missing FILE symbol in turn.
    named_entry = variant in ("named-entry", "named-owners")
    named_strong = variant in ("named-strong", "named-owners")
    traceable = named_entry and named_strong
    inherited = variant == "inherited-abi"
    emulation = None if inherited else cycle.retained_emulation(driver)
    for name, binding, value in (("weak", "weak", 7), ("strong", "global", 5)):
        marker = (f".{binding} pick\n.set pick,{name}\n"
                  f'.section .rodata.{name},"aR",@progbits\n.globl pulled_{name}\npulled_{name}: .byte {value}\n')
        cycle.assemble(work, name, cycle.function(name, f"mov ${value},%eax\nret") + marker,
                       named=name == "strong" and named_strong)
    subprocess.run(["ar", "rcs", "weak.a", "weak.o"], cwd=work, check=True)
    start = cycle.function("_start", "call strong\ncall choose\nmov %eax,%edi\nmov $60,%eax\nsyscall")
    cycle.assemble(work, "entry", start, named=named_entry)
    objects = ["entry.o", "choose.o", "strong.o", "weak.a"]
    flavor = ["--flavor=ld.lld"] if driver.name == "ld.lld" else []
    env = dict(os.environ, BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    for stage, status in enumerate([9, 5, 9]):
        body = "call weak\njmp pick" if stage == 1 else "mov $9,%eax\nret"
        cycle.assemble(work, "choose", cycle.function("choose", body + "\n.fill 16-(.-choose),1,0x90"), named=False)
        log = cycle.verify_edit(work, driver, objects, env, stage, status, mode=None, emulation=emulation)
        routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", log, re.M)
        fallback = (stage == 1 and inherited) or (stage == 2 and not traceable)
        require(routes == ["startup" if not stage or fallback else "replace-link"], log)
        if stage == 1 and inherited:
            require("the image's GNU ABI mark may go with its last unique symbol" in log, log)
        elif fallback and named_entry:
            require("could not finish tracing the callers of a section" in log, log)
        elif fallback:
            require("strong would go with what a full link drops, yet a section it keeps uses it" in log, log)

        def validate(file, reason=None):
            compare(validator, work, file, *flavor, "-static", "--gc-sections", *objects, reason=reason)

        validate("out")
        if stage == 1:
            changed = bytearray((work / "out").read_bytes())
            wrong_alias(work, changed)
            (work / "damaged").write_bytes(changed)
            # The start still calls strong at its own address.
            validate("damaged", "two addresses for strong.o:(.text.strong)")
    print(driver.name, work.name, "verified cold,", "fallback" if inherited else "replacement",
          "and", "replacement" if traceable else "fallback")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--validator", type=Path, required=True)
    args = parser.parse_args()
    for flavor in ["ld.bfd", "ld.lld"]:
        with tempfile.TemporaryDirectory() as directory:
            driver = Path(directory) / flavor
            driver.symlink_to(args.linker.resolve(strict=True))
            variants = ["original", "named-entry", "named-strong", "named-owners"]
            if flavor == "ld.lld":
                variants.append("inherited-abi")
            for variant in variants:
                work = driver.parent / variant
                work.mkdir()
                replay(work, driver, args.validator.resolve(strict=True), variant)


if __name__ == "__main__":
    main()
