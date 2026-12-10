"""Check named entry roots, header addresses and winning diagnostics on real COFF links."""

import argparse
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from pe_verify import Checker, Image
from reference_lld import EXE, reference_lld


OPTIONS = ("/entry:first", "/EnTrY:second", "/entry:absent", "/ENTRY:", "/NOENTRY")
ZERO = "zero header entry"
EMPTY = "missing entry point symbol name"
NON_DLL = "/noentry must be specified with /dll"


def assemble(work, bits):
    target = "i686-windows-msvc" if bits == 32 else "x86_64-windows-msvc"
    prefix = "_" if bits == 32 else ""
    dll_entry = "__DllMainCRTStartup@12" if bits == 32 else "_DllMainCRTStartup"
    assembly = [".text"]
    for symbol, marker in [(prefix + "first", 1), (prefix + "second", 2),
                           (prefix + "mainCRTStartup", 3), (dll_entry, 4)]:
        assembly.extend([f'.globl "{symbol}"', f'"{symbol}": mov ${marker}, %eax', "ret"])
    subprocess.run(["clang", "--target=" + target, "-x", "assembler", "-c", "-", "-o", work / "in.obj"],
                   input="\n".join(assembly) + "\n", text=True, check=True)
    member = f".text\n.globl {prefix}archived\n{prefix}archived: jmp {prefix}dependency\n"
    subprocess.run(["clang", "--target=" + target, "-x", "assembler", "-c", "-", "-o", work / "member.obj"],
                   input=member, text=True, check=True)
    subprocess.run(["llvm-ar", "rcs", work / "member.lib", work / "member.obj"], check=True)


def expected(flags, dll, native):
    names = [word.partition(":")[2] for word in flags if ":" in word]
    if native and "" in names:
        return "requires a value"
    no_entry = "/NOENTRY" in flags and (not native or flags[-1] == "/NOENTRY")
    if no_entry and not dll:
        return NON_DLL
    if names and not names[-1]:
        return EMPTY
    if names and names[-1] == "absent":
        return "absent"
    if no_entry:
        return ZERO
    return {"first": 1, "second": 2}.get(names[-1] if names else None, 4 if dll else 3)


def observe(command, flags, work, expected_result, *, coff=True):
    image = work / "image.exe"
    image.unlink(missing_ok=True)
    base = ["/nodefaultlib", "/subsystem:console", "/safeseh:no", "/out:image.exe"] if coff else ["-o", "image.exe"]
    cmd = [*command, *base, *flags]
    result = subprocess.run(cmd, cwd=work, text=True, capture_output=True, timeout=20)
    if result.returncode:
        if image.exists() or isinstance(expected_result, int) or expected_result == ZERO:
            raise AssertionError((cmd, expected_result, result.stderr, image.exists()))
        errors = result.stderr.lower()
        if expected_result in ("dependency", "absent"):
            if not any("undefined" in line and expected_result in line for line in errors.splitlines()):
                raise AssertionError((cmd, expected_result, errors))
        else:
            first_error = next((line for line in errors.splitlines() if "error" in line), "")
            if expected_result not in first_error:
                raise AssertionError((cmd, expected_result, errors))
    else:
        pe = Image(image.read_bytes())
        got = ZERO if not pe.entry else Checker(pe).read(pe.entry, 6)
        want = (bytes((0xb8, expected_result, 0, 0, 0, 0xc3)) if isinstance(expected_result, int)
                else expected_result)
        if got != want:
            raise AssertionError((cmd, expected_result, got))


def survey(linker, work):
    def alias(name):
        path = work / (name + EXE)
        if os.name == "nt":
            shutil.copy2(linker, path)
        else:
            path.symlink_to(linker)
        return [path, "--no-fork"]

    commands = [([reference_lld("lld-link")], False), (alias("lld-link"), False),
                (alias("link"), True), (alias("bald"), True)]
    mingw = [[reference_lld("ld.lld")], alias("ld.lld")]
    links = 0
    for bits in (32, 64):
        assemble(work, bits)
        for command, native in commands:
            for dll in (False, True):
                base = [*(["/dll"] if dll else []), "in.obj"]
                for length in range(4):
                    for history in itertools.product(OPTIONS, repeat=length):
                        observe(command, [*base, *history], work, expected(history, dll, native))
                        links += 1
            for history, want in [
                (["/entry:archived", "/NOENTRY"], "dependency"),
                (["/NOENTRY", "/entry:archived"], "dependency"),
                (["/entry:archived", "/entry:first", "/NOENTRY"], ZERO),
            ]:
                observe(command, ["/dll", "in.obj", "member.lib", *history], work, want)
                links += 1
            if not native:
                for history, want in [
                    (["/dll", "in.obj", "-ENTRY:", "-noENTRY", "-entry:first"], ZERO),
                    (["/dll", "in.obj", "-entry:first", "-ENTRY:"], EMPTY),
                    (["/dll", "/entry:", "missing.obj"], "missing.obj"),
                    (["/dll", "/entry:", "/fixed", "/dynamicbase", "in.obj"], "/dynamicbase"),
                ]:
                    observe(command, history, work, want)
                    links += 1
        prefix = "_" if bits == 32 else ""
        first, second, absent = [prefix + name for name in ("first", "second", "absent")]
        base = ["-m", "i386pe" if bits == 32 else "i386pep", "--dll", "--subsystem", "console", "in.obj"]
        for command in mingw:
            for history, want in [
                (["-e", ""], ZERO),
                (["-e", first, "--entry="], ZERO),
                (["--entry=", "-e", second], 2),
                (["-e", absent, "-e", ""], ZERO),
                (["--entry=" + first], 1),
            ]:
                observe(command, [*base, *history], work, want, coff=False)
                links += 1
    return links


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(f"{survey(args.linker.resolve(strict=True), Path(temp))} COFF and MinGW entry links passed")
