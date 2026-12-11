"""Check fixed Mach-O operand groups on the named and automatic drivers and pinned ld64.lld."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from macho_verify import MachO
from reference_lld import reference_lld


GROUPS = [
    ["-alias", "_first", "-fatal_warnings"],
    ["-add_empty_section", "__DATA", "--"],
    ["-sectalign", "__DATA", "__payload", "10"],
    ["-sectorder", "__DATA", "__payload", "order"],
    ["-rename_section", "__DATA", "__payload", "__ALT", "__new"],
    ["-rename_segment", "__ALT", "__LAST"],
]
FORBIDDEN = """!"#%&'()*+,-/:;<=>?@[\\]^`{|}~"""


def survey(work, command, *, reads_obsolete_order):
    image = work / "image"
    count = 0

    def link(flags, *, error=None, help_requested=False):
        nonlocal count
        count += 1
        image.unlink(missing_ok=True)
        result = subprocess.run([*command, "-arch", "arm64", "-platform_version", "macos", "11", "11",
                                 "-dylib", "-no_uuid", "-o", "image", "input.o", *flags],
                                cwd=work, capture_output=True, env=dict(os.environ, BALD_INCREMENTAL="0"), timeout=20)
        if error:
            if result.returncode <= 0 or image.exists() or error.encode() not in result.stderr:
                raise ValueError((command, flags, result.returncode, result.stderr, image.exists()))
            return result.stderr
        if result.returncode or image.exists() == help_requested or (help_requested and not result.stdout):
            raise ValueError((command, flags, result.returncode, result.stderr, image.exists()))
        return result.stdout

    def section(name):
        data = image.read_bytes()
        entry, = (s for s in MachO(data).sections if s["name"] == name)
        return entry, data[entry["offset"]:entry["offset"] + entry["size"]]

    for group in GROUPS:
        for end in range(1, len(group)):
            message = link(group[:end], error=group[0])
            assert b"requires an argument" in message or b"missing argument" in message, message
    alias, empty, align, order, section_rename, segment_rename = GROUPS
    link(alias + empty + align)
    assert "-fatal_warnings" in subprocess.check_output(["llvm-nm", "-j", image], text=True).splitlines()
    assert section("__DATA,--")[0]["size"] == 0
    assert section("__DATA,__payload")[0]["align"] == 4
    link(order)
    # Bald implements this legacy order file. Pinned LLD consumes all three
    # operands but leaves its input order intact.
    values = (0x654321ff, 0x12345678) if reads_obsolete_order else (0x12345678, 0x654321ff)
    assert section("__DATA,__payload")[1] == struct.pack("<II", *values)
    link(["-order_file", "order"])
    assert section("__DATA,__payload")[1] == struct.pack("<II", 0x654321ff, 0x12345678)
    for mappings in [section_rename + segment_rename, segment_rename + section_rename]:
        link(["-rename_section", "__DATA", "__payload", "__DEAD", "__dead",
              "-rename_segment", "__ALT", "__OLD", *mappings])
        assert section("__LAST,__new")[1] == struct.pack("<II", 0x12345678, 0x654321ff)

    prefix = "invalid name for segment or section: "
    for ch in [*(chr(i) for i in range(1, 128)), "é", "汽", "🙂"]:
        name = "X" + ch + "Y"
        link(["-rename_segment", name, "__OTHER"], error=prefix + name if ch in FORBIDDEN else None)
    for group in (section_rename, segment_rename):
        for i in range(1, len(group)):
            bad = group.copy()
            bad[i] = "bad-"
            link(bad + group, error=prefix + "bad-")
    bad = ["-rename_segment", "bad1-", "bad2-", "-rename_section", "bad3-", "bad4-", "bad5-", "bad6-"]
    ordered = [b"bad5-", b"bad6-", b"bad3-", b"bad4-", b"bad2-", b"bad1-"]
    for limit in (0, 1, 2, len(ordered) - 1, len(ordered), 20):
        message = link([f"--error-limit={limit}", *bad], error=prefix + "bad5-")
        actual = [line.split(prefix.encode(), 1)[1] for line in message.splitlines() if prefix.encode() in line]
        assert actual == ordered[:limit or None], (command, limit, message)
        assert (b"too many errors" in message) == (0 < limit < len(ordered)), message
    link(bad + ["-help"], help_requested=True)
    message = link(bad + ["-rename_section"], error="-rename_section")
    assert prefix.encode() not in message
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    linker = parser.parse_args().linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        subprocess.run(["clang", "--target=arm64-apple-macos11", "-x", "assembler", "-c", "-", "-o", work / "input.o"],
                       input=b".section __DATA,__payload\n.globl _first\n_first: .long 0x12345678\n"
                             b".globl _second\n_second: .long 0x654321ff\n.subsections_via_symbols\n", check=True)
        (work / "order").write_text("_second\n_first\n")
        cases = 0
        for name in ["ld64.lld", "bald"]:
            exe = work / name
            exe.symlink_to(linker)
            cases += survey(work, [exe, "--no-fork"], reads_obsolete_order=True)
        cases += survey(work, [reference_lld("ld64.lld")], reads_obsolete_order=False)
        print(f"Verified {cases} Mach-O compound-option invocations across three drivers.")


if __name__ == "__main__":
    main()
