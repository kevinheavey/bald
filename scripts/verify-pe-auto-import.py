"""Link references to DLL data under COFF and MinGW auto-import settings."""

import argparse
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import EXE, reference_lld


def objects(work):
    provider = ".data\n.globl datum\ndatum: .long 37\n"
    # GNU ld can reference the CRT relocation hook even for a refptr-only image.
    entry = ".text\n.globl _pei386_runtime_relocator\n_pei386_runtime_relocator: retq\n.globl entry\nentry:\nmovq {}(%rip), %rax\nmovl (%rax), %eax\nretq\n"
    refptr = ('.section .rdata$.refptr.datum,"dr",discard,.refptr.datum\n'
              '.globl .refptr.datum\n.refptr.datum: .quad datum\n')
    for name, source in (("provider", provider), ("indirect", entry.format(".refptr.datum") + refptr),
                         ("explicit", entry.format("__imp_datum"))):
        subprocess.run(["clang", "--target=x86_64-windows-gnu", "-x", "assembler", "-c", "-", "-o", name + ".obj"],
                       input=source, cwd=work, text=True, check=True)
    subprocess.run([reference_lld("lld-link"), "/dll", "/noentry", "/machine:x64", "/export:datum,DATA",
                    "/out:provider.dll", "/implib:provider.lib", "provider.obj"], cwd=work, check=True)


def link(command, words, work, enabled):
    image = work / "out.exe"
    image.unlink(missing_ok=True)
    args = [*command, *words, "provider.lib"]
    result = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=20,
                            env={**os.environ, "BALD_CACHE": "0", "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL": "0"})
    if enabled:
        if result.returncode:
            raise AssertionError((args, result.stderr))
        imports = subprocess.check_output(["llvm-readobj", "--coff-imports", image], text=True)
        if "Name: provider.dll" not in imports or "Symbol: datum (" not in imports:
            raise AssertionError((args, imports))
    elif (result.returncode <= 0 or image.exists() or "datum" not in result.stderr or
          not any(word in result.stderr.lower() for word in ("undefined", "unresolved"))):
        raise AssertionError((args, result.returncode, result.stderr, image.exists()))


def coff_survey(command, work):
    count = 0
    options = ["/auto-import:no", "/auto-import", "/lldmingw"]
    for length in range(4):
        for history in itertools.product(options, repeat=length):
            last = next((opt for opt in reversed(history) if opt != "/lldmingw"), None)
            enabled = "/lldmingw" in history if last is None else last == "/auto-import"
            link(command, [*history[:1], "indirect.obj", *history[1:]], work, enabled)
            count += 1
    for history in ([], ["/auto-import:no"], ["/auto-import:no", "/lldmingw"]):
        link(command, [*history, "explicit.obj"], work, True)
        count += 1
    return count


def gnu_survey(command, work):
    count = 0
    for length in range(4):
        for history in itertools.product(["--enable-auto-import", "--disable-auto-import"], repeat=length):
            link(command, [*history[:1], "indirect.obj", *history[1:]], work,
                 not history or history[-1] == "--enable-auto-import")
            count += 1
    link(command, ["--disable-auto-import", "explicit.obj"], work, True)
    return count + 1


def forwarded_survey(command, work):
    count = 0
    for direct, forwarded, enabled in [
        ("--enable-auto-import", "--Xlink=-auto-import:no", False),
        ("--disable-auto-import", "--Xlink=-auto-import", True),
    ]:
        for first, last in [(direct, forwarded), (forwarded, direct)]:
            link(command, [first, "indirect.obj", last], work, enabled)
            count += 1
    return count


def survey(bald, gnu, work):
    objects(work)
    commands = {}
    for driver in ("lld-link", "ld.lld", "ld.bfd", "bald"):
        alias = work / (driver + EXE)
        if os.name == "nt":
            shutil.copyfile(bald, alias)
        else:
            alias.symlink_to(bald)
        commands[driver] = [alias, "--no-fork"]
    count = 0
    for command in ([reference_lld("lld-link")], commands["lld-link"], commands["bald"]):
        count += coff_survey([*command, "/nologo", "/entry:entry", "/subsystem:console", "/nodefaultlib",
                             "/out:out.exe"], work)
    for command in ([reference_lld("ld.lld")], [gnu], commands["ld.lld"], commands["ld.bfd"], commands["bald"]):
        count += gnu_survey([*command, "-m", "i386pep", "-e", "entry", "--subsystem", "console", "-o", "out.exe"], work)
    for command in ([reference_lld("ld.lld")], commands["ld.lld"]):
        count += forwarded_survey([*command, "-m", "i386pep", "-e", "entry", "--subsystem", "console",
                                   "-o", "out.exe"], work)
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--gnu-ld", default="ld.bfd", help="GNU ld with i386pep support")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        print(f"{survey(args.linker.resolve(strict=True), args.gnu_ld, Path(temp))} PE data-import links passed")
