#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Keep `sorry` out of the Lean files.

Lean accepts it in place of any proof and only warns. The suites refuse the
warning, but they do not read a file that no suite or catalog lists.
"""

from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SORRY = re.compile(r"\bsorry(?:Ax)?\b")


def main():
    names = subprocess.run(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean"],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout.split("\0")
    found = []
    for name in filter(None, names):
        path = ROOT / name
        # A deleted file stays in the index until the deletion is staged.
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        if "sorry" not in text:
            continue
        for number, line in enumerate(text.splitlines(), 1):
            if SORRY.search(line):
                found.append(f"{name}:{number}: {line.strip()}")
    if found:
        print("these Lean files contain `sorry`:", *found, sep="\n", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
