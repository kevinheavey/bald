"""Capture option-looking operands and replay each archive with Bald and the reference linker."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tarfile
import tempfile

from macho_verify import MachO
from reference_lld import reference_lld
from static_elf_verification import build_linker, verify_policy_harnesses


def run(driver, words, cwd):
    env = dict(os.environ, SOURCE_DATE_EPOCH="1", BALD_CACHE="0", BALD_INCREMENTAL="0")
    env.pop("LLD_REPRODUCE", None)
    result = subprocess.run([*driver, *words], cwd=cwd, capture_output=True, timeout=10, env=env)
    if result.returncode:
        raise RuntimeError((driver, words, cwd, result.stderr))


def capture_case(work, driver, reference, flags, group, output, *, expected_tail=None, section=None):
    source = work / "source"
    replay = work / "extracted"
    if replay.exists():
        shutil.rmtree(replay)
    replay.mkdir()
    # Hide the original input during both replays. A successful replay must use the archive.
    words = [*flags, *group, "input.o"]
    run(reference, words, source)
    expected_ref = (source / output).read_bytes()
    (source / output).unlink()
    run(driver, ["--reproduce=case.tar", *words], source)
    expected_bald = (source / output).read_bytes()
    (source / output).unlink()
    if section:
        name, payload = section
        for image in (expected_bald, expected_ref):
            found = [entry for entry in MachO(image).sections if entry["name"] == name]
            assert len(found) == 1, (group, name, found)
            offset, size = found[0]["offset"], found[0]["size"]
            assert image[offset:offset + size] == payload, (group, name)
    with tarfile.open(source / "case.tar") as bundle:
        bundle.extractall(replay, filter="data")
    (source / "case.tar").unlink()
    archive = replay / "case"
    rsp = (archive / "response.txt").read_bytes()
    tokens = shlex.split(os.fsdecode(rsp))
    if expected_tail is None:
        assert any(tokens[i:i + len(group)] == group for i in range(len(tokens))), (driver, group, tokens)
    else:
        assert tokens[-len(expected_tail):] == expected_tail, (driver, group, tokens)
    hidden = work / "hidden"
    source.rename(hidden)
    try:
        run(driver, ["@response.txt"], archive)
        assert (archive / output).read_bytes() == expected_bald, (driver, group, "Bald replay")
        (archive / output).unlink()
        # BFD does not accept the --chroot directive supplied for Bald's ELF replay.
        if Path(reference[0]).name == "ld.bfd":
            prefix = b'"--chroot"\n"."\n'
            rsp = rsp.removeprefix(prefix)
        (archive / "reference.rsp").write_bytes(rsp)
        run(reference, ["@reference.rsp"], archive)
        assert (archive / output).read_bytes() == expected_ref, (reference, group, "reference replay")
    finally:
        hidden.rename(source)


def output_operand_survey(work, driver, reference, defaults):
    for value in ["-L", "--library-path", "--sysroot", "--rpath-link", "-filelist", "--reproduce", "--"]:
        capture_case(work, driver, reference, defaults, ["-o", value], value)
    return 7


def symbol_operand_survey(work, driver, reference, defaults, owner):
    for value in ["--reproduce=swallowed.tar", "--rsp-quoting=windows", "-Lunclaimed", "-filelist", "--", "input.o"]:
        capture_case(work, driver, reference, [*defaults, "-o", "image"], [owner, value], "image")
    return 6


def wasm_literal_tail_survey(work, driver, reference):
    source = work / "source"
    for filename in ["--reproduce", "--rsp-quoting", "-Ldecoy"]:
        path = source / filename
        path.hardlink_to(source / "input.o")
        flags = ["--no-entry", "--export=value", "-o", "image", "--export-if-defined", "--"]
        # LLVM's Wasm driver accepts an explicit relative filename here.
        # Bald also accepts a positional separator and a bare switch-looking filename.
        run(reference, [*flags, "./" + filename], source)
        expected_ref = (source / "image").read_bytes()
        run(driver, ["--reproduce=tail.tar", *flags, "--", filename], source)
        expected_bald = (source / "image").read_bytes()
        with tempfile.TemporaryDirectory(dir=work) as temp:
            with tarfile.open(source / "tail.tar") as bundle:
                bundle.extractall(temp, filter="data")
            replay = Path(temp) / "tail"
            rsp = (replay / "response.txt").read_bytes()
            archived = str(path.relative_to(path.anchor))
            assert shlex.split(os.fsdecode(rsp))[-4:] == ["--export-if-defined", "--", "--", archived]
            hidden = work / "hidden"
            source.rename(hidden)
            try:
                run(driver, ["@response.txt"], replay)
                assert (replay / "image").read_bytes() == expected_bald
                (replay / "image").unlink()
                run(reference, [*flags, archived], replay)
                assert (replay / "image").read_bytes() == expected_ref
            finally:
                hidden.rename(source)
        path.unlink()
    return 3


def macho_compound_operand_survey(work, driver, reference, defaults):
    source = work / "source"
    groups = [
        ["-add_empty_section", "__DATA", "input.o"], ["-alias", "_value", "input.o"],
        ["-move_to_ro_segment", "input.o", "list"], ["-move_to_rw_segment", "input.o", "list"],
        ["-section_order", "__DATA", "list"], ["-segaddr", "__DATA", "10000"],
        ["-seg_page_size", "__DATA", "1000"], ["-sectobjectsymbols", "__DATA", "input.o"],
        ["-platform_version", "macos", "11", "11"], ["-sectcreate", "__DATA", "input.o", "chunk"],
        ["-segcreate", "__DATA", "input.o", "chunk"], ["-sectorder", "__TEXT", "__text", "list"],
        ["-sectalign", "__DATA", "xx", "10"], ["-segprot", "__DATA", "rw-", "rw-"],
        ["-rename_segment", "__DATA", "input.o"], ["-rename_section", "__DATA", "xx", "__DATA", "input.o"],
        ["-sectcreate", "chunk", "chunk", "chunk"], ["-sectcreate", "__DATA", "--", "chunk"],
    ]
    payload = b"section contents\n"
    (source / "chunk").write_bytes(payload)
    (source / "list").write_text("_value\n")
    schema = Path(__file__).resolve().parents[1] / "crates/bald-driver-options/src/macho.txt"
    compound = {row[1] for line in schema.read_text().splitlines()
                if (row := line.split()) and row[0] in ("6", "7", "8")}
    assert {group[0] for group in groups} == compound

    def archived(name):
        return str((source / name).relative_to(source.anchor))

    for group in groups:
        expected = group.copy()
        has_file = group[0] in ("-sectcreate", "-segcreate", "-sectorder")
        # Record each distinct literal as an input. A spelling-based lookup
        # would change it. Let the tested option supply its own file operand.
        inputs = []
        literals = set(group[1:3] if has_file else group[1:]) - {"input.o"}
        if has_file:
            literals.discard(group[3])
        for i, word in enumerate(sorted(literals)):
            path = source / word
            if not path.exists():
                path.write_bytes(payload)
            inputs.extend(["-sectcreate", "__DATA", f"fixture{i}", word])
        if has_file:
            expected[3] = archived(group[3])
        section = (",".join(group[1:3]), payload) if group[0] in ("-sectcreate", "-segcreate") else None
        flags = [*defaults, "-o", "image", *inputs, "-sectcreate", "__DATA", "xx", "chunk"]
        capture_case(work, driver, reference, flags, group, "image",
                     expected_tail=[*expected, archived("input.o")], section=section)
    return len(groups)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="use an existing universal binary and skip the Kani run and build")
    supplied = parser.parse_args().linker
    if supplied:
        linker = supplied.resolve(strict=True)
    else:
        native = [name + "_capture_consumes_the_output_operand" for name in ("elf", "gnu_elf", "gnu_pe", "macho", "mingw")]
        verify_policy_harnesses([*native, "wasm_capture_preserves_claimed_delimiter_and_entire_literal_tail",
                                "macho_compound_operands_relocate_only_the_section_input_file"],
                                ('operand == "--" && name == "-filelist"', 'operand == "--" && file == "--reproduce"',
                                 'index == 3 && exists && !probed'),
                                package="bald-reproduce", target="--lib")
        linker = build_linker("bald")
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for fmt, target, defaults, owner, programs, llvm in [
            ("elf", "x86_64-linux-gnu", ["-shared"], "--undefined", ["ld.lld", "ld.bfd", "bald"], "ld.lld"),
            ("wasm", "wasm32", ["--no-entry"], "--export-if-defined", ["wasm-ld", "bald"], "wasm-ld"),
            ("macho", "arm64-apple-macos11", ["-arch", "arm64", "-platform_version", "macos", "11", "11",
                                            "-dylib", "-no_uuid", "-install_name", "stable"], None, ["ld64.lld", "bald"], "ld64.lld"),
            ("pe", "x86_64-windows-gnu", ["-m", "i386pep", "-e", "value", "--no-insert-timestamp"],
             None, ["ld.lld", "ld.bfd"], "ld.lld"),
        ]:
            work = root / fmt
            source = work / "source"
            source.mkdir(parents=True)
            subprocess.run(["clang", "--target=" + target, "-x", "c", "-c", "-", "-o", source / "input.o"],
                           input=b"int value(void) { return 17; }", check=True)
            for name in programs:
                exe = work / name
                exe.symlink_to(linker)
                command = [exe]
                ref = shutil.which("ld.bfd") if name == "ld.bfd" else reference_lld(llvm)
                if fmt == "macho":
                    total += macho_compound_operand_survey(work, command, [ref], defaults)
                    if name == "bald":
                        continue
                total += output_operand_survey(work, command, [ref], defaults)
                if fmt == "wasm":
                    total += wasm_literal_tail_survey(work, command, [ref])
                if owner:
                    total += symbol_operand_survey(work, command, [ref], defaults, owner)
    print(f"Verified {total} capture cases, each with direct and archived links on Bald and the reference.")


if __name__ == "__main__":
    main()
