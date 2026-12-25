#!/usr/bin/env python3
"""Check that a linked program is right for the command that made it.

    scripts/check-linked-program.py LINKER WORD...       # a linker's command, such as ld.bfd -static -o prog crt1.o main.o ...
    scripts/check-linked-program.py --driver gcc -static main.o -o prog

The program is the file after -o. The name of the linker says whose rules hold: those of GNU ld for `ld.bfd`, and those of LLD for `ld.lld` and
`bald`. A plain `ld` can be either, so it needs `--flavor ld.bfd` or `--flavor ld.lld`. With --driver, the compiler driver says which words it passes to
which linker. Nothing is linked: the program and its inputs have to be there. The answer is one line, and the exit status says the same:

    correct    0  The program is correct. `verdict_sound` in verification/ShortVerdictProofs.lean proves that this answer is right.
    wrong      1  The program breaks the detailed description, and the line says which conditions. The checker can be stricter than the
                  short description, so look at the program before you blame a linker.
    no answer  2  The checker does not know this kind of command or program, or finds no places for its sections. This says nothing about the program. If it is damaged,
                  the line often says where: the search stops at the first reference that differs.

It knows static x86-64 programs, also as PIEs, for GNU ld's rules. See clanker-docs/short-program.md. The first run builds the checker, which
needs Lean and takes a while. --checker PATH uses a ShortVerdictMain that is built already.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
from link_reference_tools import driver_arguments  # noqa: E402

ANSWERS = {"correct": 0, "wrong": 1, "no answer": 2}


def built():
    """Build the checker, or find that it is up to date."""
    out = Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target")) / "short-verdict"
    out.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_PATH": str(out.resolve())}
    p = subprocess.run([sys.executable, ROOT / "scripts" / "compile-lean.py", "--deps", "--opt", "2", "--exe", "ShortVerdictMain", "ShortVerdictMain"],
                       cwd=ROOT / "verification", env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode != 0:
        sys.stderr.write(p.stdout[-4000:])
        return None
    return out / "ShortVerdictMain"


def linker_of(driver):
    """The name of the linker that a compiler driver calls."""
    chosen = [w.split("=", 1)[1] for w in driver if w.startswith("-fuse-ld=")]
    if chosen:
        return {"bfd": "ld.bfd", "lld": "ld.lld"}.get(chosen[-1], chosen[-1])
    folders = [w for w in driver if w.startswith("-B")]
    path = subprocess.run([driver[0], *folders, "-print-prog-name=ld"], text=True, capture_output=True).stdout.strip()
    name = os.path.basename(os.path.realpath(shutil.which(path) or path))
    # Its name can start with the target, as in x86_64-linux-gnu-ld.bfd.
    return next((x for x in ("ld.bfd", "ld.lld") if name == x or name.endswith("-"+x)), name)


def main():
    # The options of this script come first. All that follows belongs to the linker, also what starts with a dash.
    words, given, driver = sys.argv[1:], None, False
    while words and words[0] in ("--driver", "--checker"):
        if words.pop(0) == "--driver":
            driver = True
        elif words:
            given = Path(words.pop(0))
    if not words or words[0] in ("-h", "--help"):
        print(__doc__.strip())
        return 0 if words else 2
    try:
        words = [linker_of(words), *driver_arguments(*words)] if driver else words
    except (AssertionError, OSError) as e:
        print(f"no answer: the driver does not say what it links: {e}")
        return 2
    outputs = [b for a, b in zip(words, words[1:]) if a == "-o"]
    program = Path(outputs[-1] if outputs else "a.out")
    checker = given or built()
    if checker is None or not program.is_file() or "," in str(program):
        print("no answer: " + ("the checker does not build" if checker is None else f"there is no file {program}, or its name has a comma"))
        return 2
    p = subprocess.run([checker.resolve(), program, *words], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = p.stdout.splitlines()
    answer = next((a for a in ANSWERS if len(lines) == 1 and lines[0].startswith(a + " ")), None)
    # Only a line that says so, together with the exit status, counts as correct.
    if answer is None or p.returncode != ANSWERS[answer]:
        print("no answer: the checker stopped: " + " ".join(lines)[-500:])
        return 2
    print(lines[0])
    return ANSWERS[answer]


if __name__ == "__main__":
    sys.exit(main())
