"""Capture option-looking operands and replay each archive with Bald and the reference linker."""
import argparse
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tarfile
import tempfile

from reference_lld import reference_lld
from static_elf_verification import build_linker, verify_policy_harnesses


def run(driver, words, cwd):
    env = dict(os.environ, SOURCE_DATE_EPOCH="1", BALD_CACHE="0", BALD_INCREMENTAL="0")
    env.pop("LLD_REPRODUCE", None)
    result = subprocess.run([*driver, *words], cwd=cwd, capture_output=True, timeout=10, env=env)
    if result.returncode:
        raise RuntimeError((driver, words, cwd, result.stderr))


def capture_case(work, driver, reference, flags, group, output):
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
    with tarfile.open(source / "case.tar") as bundle:
        bundle.extractall(replay, filter="data")
    (source / "case.tar").unlink()
    archive = replay / "case"
    rsp = (archive / "response.txt").read_bytes()
    tokens = shlex.split(os.fsdecode(rsp))
    assert any(tokens[i:i + len(group)] == group for i in range(len(tokens))), (driver, group, tokens)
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, help="use an existing universal binary and skip the Kani run and build")
    supplied = parser.parse_args().linker
    if supplied:
        linker = supplied.resolve(strict=True)
    else:
        native = [name + "_capture_consumes_the_output_operand" for name in ("elf", "gnu_elf", "gnu_pe", "macho", "mingw")]
        verify_policy_harnesses([*native, "wasm_capture_preserves_claimed_delimiter_and_entire_literal_tail"],
                                ('operand == "--" && name == "-filelist"', 'operand == "--" && file == "--reproduce"'),
                                package="bald-reproduce", target="--lib")
        linker = build_linker("bald")
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for fmt, target, defaults, owner, programs, llvm in [
            ("elf", "x86_64-linux-gnu", ["-shared"], "--undefined", ["ld.lld", "ld.bfd", "bald"], "ld.lld"),
            ("wasm", "wasm32", ["--no-entry"], "--export-if-defined", ["wasm-ld", "bald"], "wasm-ld"),
            ("macho", "arm64-apple-macos11", ["-arch", "arm64", "-platform_version", "macos", "11", "11",
                                            "-dylib", "-no_uuid", "-install_name", "stable"], None, ["ld64.lld"], "ld64.lld"),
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
                total += output_operand_survey(work, command, [ref], defaults)
                if fmt == "wasm":
                    total += wasm_literal_tail_survey(work, command, [ref])
                if owner:
                    total += symbol_operand_survey(work, command, [ref], defaults, owner)
    print(f"Verified {total} capture cases, each with direct and archived links on Bald and the reference.")


if __name__ == "__main__":
    main()
