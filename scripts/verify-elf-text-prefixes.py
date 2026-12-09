"""Verify that -z keep-text-section-prefix and --icf select the same output-section boundaries."""
import argparse
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from elf_facts import Elf
from reference_lld import reference_lld
from static_elf_verification import assemble

STEMS = ("hot", "unknown", "unlikely", "startup", "exit", "split")
KEEP, DROP = "keep-text-section-prefix", "nokeep-text-section-prefix"


def fixture(work):
    assembly = [".text", ".globl _start", "_start: ret"]
    members = {}
    for base in (".text", ".ltext"):
        flags = "axl" if base == ".ltext" else "ax"
        for stem in STEMS:
            # Include both exact and dotted matches and misleading near-matches.
            for suffix, kept in [(stem, stem), (stem + ".part", stem), (stem + "ter", None)]:
                input_name = f"{base}.{suffix}"
                name = f"clone{len(members)}"
                members[name] = (input_name, base, f"{base}.{kept}" if kept else base)
                assembly += [f'.section {input_name},"{flags}",@progbits', f".globl {name}", f".hidden {name}",
                             f".type {name},@function", f"{name}: mov $42, %eax", "ret"]
    assembly.append('.section .note.GNU-stack,"",@progbits')
    (work / "input.o").write_bytes(assemble(work, "\n".join(assembly) + "\n"))
    # A replacing script intentionally puts hot and unlikely code together.
    script = """SECTIONS {
        . = 0x400000;
        .priority : { *(.text.hot .text.hot.* .text.unlikely .text.unlikely.*) }
        .ordinary : { *(.text .text.*) }
        .large_priority : { *(.ltext.hot .ltext.hot.* .ltext.unlikely .ltext.unlikely.*) }
        .large_ordinary : { *(.ltext .ltext.*) }
    }"""
    (work / "layout.ld").write_text(script)
    return members


def output_name(member, keep, partial, scripted):
    original, merged, kept = member
    if partial:
        return original
    if scripted:
        priority = kept in (merged + ".hot", merged + ".unlikely")
        if merged == ".ltext":
            return ".large_priority" if priority else ".large_ordinary"
        return ".priority" if priority else ".ordinary"
    return kept if keep else merged


def check_image(image, members, keep, fold, partial, unique=(), scripted=False):
    elf = Elf(image.read_bytes())
    if (elf.type, elf.machine) != (1 if partial else 2, 62):
        raise ValueError(("unexpected ELF header", elf.type, elf.machine))
    symtab, = [s for s in elf.sections if s["type"] == 2]
    symbols = [s for s in elf.symbols(symtab) if s["name"] in members]
    if len(symbols) != len(members) or {s["name"] for s in symbols} != members.keys():
        raise ValueError("missing or duplicated function symbol")
    groups = {}
    for symbol in symbols:
        name = symbol["name"]
        expected = output_name(members[name], keep, partial, scripted)
        actual = elf.section_name(symbol["shndx"])
        if actual != expected:
            raise ValueError((name, members[name][0], actual, expected))
        # A relocatable symbol's value is relative to its section. Including
        # the index also distinguishes zero-offset functions in distinct sections.
        identity = (symbol["shndx"], symbol["value"])
        groups.setdefault(identity, set()).add(name)
    expected_groups = {}
    for name, member in members.items():
        key = output_name(member, keep, partial, scripted) if fold and not partial and name not in unique else name
        expected_groups.setdefault(key, set()).add(name)
    actual = {frozenset(group) for group in groups.values()}
    expected = {frozenset(group) for group in expected_groups.values()}
    if actual != expected:
        raise ValueError(("unexpected folding", actual - expected, expected - actual))


def link(work, command, args):
    output = work / "image"
    output.unlink(missing_ok=True)
    run = subprocess.run([*command, *args, "-o", output], cwd=work, capture_output=True, text=True, timeout=20)
    if run.returncode or run.stderr:
        raise ValueError((command, args, run.returncode, run.stderr))
    return output


def survey(work, command, members):
    histories = [(), (KEEP,), (DROP,), (KEEP, DROP), (DROP, KEEP)]
    count = 0
    isolated = tuple(name for name, (original, _, _) in members.items()
                     if original in (".text.hot", ".ltext.hotter"))
    for partial_keyword in (None, KEEP, DROP):
        source = "input.o"
        if partial_keyword is not None:
            args = ["-r", "input.o", "-z", partial_keyword]
            image = link(work, command, args)
            check_image(image, members, False, False, True)
            source = "partial.o"
            image.replace(work / source)
            count += 1
        for history, fold, unique, scripted in product(histories, (False, True), ((), isolated), (False, True)):
            # Put the input between competing settings and use both operand forms.
            args = ["--icf=all" if fold else "--icf=none"]
            if scripted:
                args.extend(["-T", "layout.ld"])
            args.extend("--keep-unique=" + name for name in unique)
            if history:
                args.extend(["-z", history[0]])
            args.append(source)
            if len(history) == 2:
                args.append("-z" + history[1])
            try:
                check_image(link(work, command, args), members, bool(history and history[-1] == KEEP), fold, False, unique, scripted)
            except ValueError as e:
                raise ValueError((command, partial_keyword, args, e)) from e
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bald", required=True, type=Path)
    bald = parser.parse_args().bald.resolve(strict=True)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "ld.lld").symlink_to(bald)
        (work / "bald").symlink_to(bald)
        members = fixture(work)
        commands = [
            ("pinned ld.lld", [reference_lld("ld.lld")]),
            ("named Bald", [work / "ld.lld", "--no-fork"]),
            ("explicit LLD flavor", [work / "bald", "-flavor", "ld.lld", "--no-fork"]),
            ("automatic Bald", [work / "bald", "--no-fork"]),
        ]
        for label, command in commands:
            print(f"{label}: {survey(work, command, members)} links", flush=True)


if __name__ == "__main__":
    main()
