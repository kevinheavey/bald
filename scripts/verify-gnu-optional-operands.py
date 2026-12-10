"""Check GNU emulation precedence, -G operand ownership, ELF output and native path fallback."""

import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile


def invoke(command, args, work, env=None):
    return subprocess.run([*command, *args], cwd=work, capture_output=True, timeout=20, env=env)


def image(command, args, work, output, expected_type, env=None):
    output.unlink(missing_ok=True)
    result = invoke(command, args, work, env=env)
    if result.returncode or result.stdout or result.stderr:
        raise AssertionError((command, args, result.returncode, result.stdout, result.stderr))
    data = output.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 16)[0] != expected_type:
        raise AssertionError((args, data[:20]))
    if expected_type == 2 and subprocess.run([output], timeout=5).returncode != 19:
        raise AssertionError((args, "incorrect executable result"))


def gnu_emulation_survey(work, reference, bald):
    total = 0
    env = {**os.environ, "LC_ALL": "C"}
    env.pop("LDEMULATION", None)
    commands = [[reference], *bald]

    def check_message(command, words, expected, configured=None):
        nonlocal total
        result = invoke(command, words, work, env={**env, "LDEMULATION": configured} if configured else env)
        if expected is None:
            ok = result.returncode == 0 and result.stdout.startswith(b"GNU ld") and not result.stderr
        else:
            first = result.stderr.splitlines()[:1]
            if expected == "missing":
                needles = (b"missing argument to -m", b"-m requires an argument")
            else:
                needles = tuple((prefix + expected).encode() for prefix in
                                ("unrecognised emulation mode: ", "unsupported emulation "))
            ok = result.returncode == 1 and not result.stdout and any(n in line for n in needles for line in first)
        if not ok:
            raise AssertionError((command, words, configured, result.returncode, result.stdout[:120], result.stderr[:220]))
        total += 1

    out = work / "emulation-output"
    names = ("elf_x86_64", "wrong")
    for first, last, attached1, attached2 in product(names, names, (False, True), (False, True)):
        a = ["-m" + first] if attached1 else ["-m", first]
        b = ["-m" + last] if attached2 else ["-m", last]
        for words in (["--version", *a, *b], [*a, "--version", *b], [*a, *b, "--version"]):
            for command in commands:
                check_message(command, words, last if last == "wrong" else None, "wrong-default")
        for command in commands:
            words = [*a, *b, "entry.o", "-o", out.name]
            if last == "wrong":
                out.write_bytes(b"previous output")
                check_message(command, words, last, "wrong-default")
                if out.read_bytes() != b"previous output":
                    raise AssertionError((command, words, "invalid emulation replaced an existing output"))
            else:
                image(command, words, work, out, 2, env={**env, "LDEMULATION": "wrong-default"})
                total += 1

    # BFD ignores precisely these CPU flags when scanning for the emulation.
    hints = ["-m486", *("-mips" + str(n) for n in range(1, 6)),
             *("-mips" + width + revision for width in ("32", "64") for revision in ("", "r2", "r3", "r5", "r6"))]
    for command in commands:
        for hint in hints:
            check_message(command, ["--version", hint], None)
            image(command, ["-melf_x86_64", hint, "entry.o", "-o", out.name], work, out, 2, env=env)
            total += 1
        for words, error in [(["--version", "-m"], "missing"), (["--version", "-m", "486"], "486"),
                             (["--version", "-mips64r4"], "ips64r4"), (["--version"], "wrong-default")]:
            check_message(command, words, error, "wrong-default")

        # BFD's raw emulation prescan sees inside output operands. Give it a
        # relative path for the same file. Bald must preserve the literal name.
        name = "-mwrong"
        path = "./" + name if command == commands[0] else name
        for option in ["-o", "--output"]:
            image(command, ["-m", "wrong", "-melf_x86_64", option, path, "entry.o"], work, work / name, 2, env=env)
            total += 1
    for command in bald:
        check_message(command, ["--version", "-map", "output.map", "-o", "-mwrong"], None)
        check_message(command, ["--version", "-map-w"], None)
    return total


def small_data_survey(work, commands):
    obj = work / "entry.o"
    output = work / "out"
    total = 0
    for name in ["08", "019", "0x", "0xg", "1.o", "7tail", "+2"]:
        shutil.copyfile(obj, work / name)
    for command in commands:
        for number in ["0", "07", "10", "0x1A", "184467440737095516160"]:
            for args in [["-G", number], ["-G" + number], ["--gpsize", number], ["--gpsize=" + number]]:
                image(command, [*args, "entry.o", "-o", output], work, output, 2)
                total += 1
        for name in ["entry.o", "+2"]:
            image(command, ["-G", name, "-o", output], work, output, 3)
            total += 1
        image(command, ["-G", "-o", "--fatal-warnings", "entry.o"], work, work / "--fatal-warnings", 3)
        total += 1
        for name, other_input in product(["08", "019", "0x", "0xg", "1.o", "7tail"], [(), ("entry.o",)]):
            for option in [["-G", name], ["-G" + name], ["--gpsize", name], ["--gpsize=" + name]]:
                output.unlink(missing_ok=True)
                args = [*option, *other_input, "-o", output]
                result = invoke(command, args, work)
                lines = result.stderr.decode().splitlines()
                if (result.returncode != 1 or len(lines) != 1 or not lines[0].endswith(f"invalid number `{name}'")
                        or output.exists()):
                    raise AssertionError((command, args, result.returncode, lines, output.exists()))
                total += 1
    return total


def worker_and_path_survey(work, commands, automatic):
    # GNU BFD has no --threads extension. The native parser must preserve a
    # following option even when byte transport is active elsewhere in argv.
    total = 0
    for command in commands:
        # The automatic ELF personality also uses --threads as its default
        # ThinLTO job count, whose grammar is decimal.
        for leaf, workers in product([b"ascii-name", b"native-\xff"], [(), ("2",)]):
            output = work / os.fsdecode(leaf)
            image(command, ["--threads", *workers, "-o", leaf, "entry.o"], work, output, 2)
            total += 1
        for leaf in [b"ascii-name", b"native-\xff"]:
            args = ["--threads", "0x2", "-o", leaf, "entry.o"]
            output = work / os.fsdecode(leaf)
            if command == automatic:
                output.unlink(missing_ok=True)
                result = invoke(command, args, work)
                if result.returncode != 1 or b"--thinlto-jobs: invalid job count: 0x2" not in result.stderr or output.exists():
                    raise AssertionError((command, args, result.returncode, result.stderr))
                total += 1
                args.insert(0, "--thinlto-jobs=3")
            image(command, args, work, output, 2)
            total += 1
        for workers in ["08", "184467440737095516160"]:
            result = invoke(command, ["--threads", workers, "-o", "bad", "entry.o"], work)
            if result.returncode == 0 or workers.encode() not in result.stderr or (work / "bad").exists():
                raise AssertionError((command, workers, result.stderr))
            total += 1
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--gnu-ld", default="ld.bfd")
    args = parser.parse_args()
    linker = args.linker.resolve(strict=True)
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        named = work / "ld.bfd"
        named.symlink_to(linker)
        subprocess.run(["clang", "--target=x86_64-linux-gnu", "-c", "-x", "assembler", "-", "-o", work / "entry.o"],
                       input=b".globl _start\n_start:\n mov $60,%eax\n mov $19,%edi\n syscall\n", check=True)
        automatic = [linker, "--no-fork"]
        bald = [[named, "--no-fork"], [linker, "--flavor", "ld.bfd", "--no-fork"], automatic]
        small = small_data_survey(work, [[args.gnu_ld], *bald])
        workers = worker_and_path_survey(work, bald, automatic)
        emulations = gnu_emulation_survey(work, args.gnu_ld, bald[:2])
    print(f"Checked {small} GNU small-data links, {workers} Bald worker/path links and {emulations} GNU emulation invocations.")
