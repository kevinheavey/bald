#!/usr/bin/env python3
"""Check the translator on the small crates in fixtures/.

Each of them holds a case that was once translated wrongly. The tests must pass
in both languages, and the translator must report exactly the functions below.
"""
import re
import shutil
import sys
import tempfile
from pathlib import Path

from check import ENV, HERE, run
from mutants import verdicts

REPORTED = {"lazy_split": [], "uncalled": ["generic", "takes_closure", "lends"]}


def main():
    built = run(["cargo", "build", "--release"], 1200, cwd=HERE, env=ENV)
    if built.returncode:
        sys.exit(built.stderr)
    failed = False
    for name, expected in REPORTED.items():
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / name
            shutil.copytree(HERE / "fixtures" / name, root)
            verdict, why = verdicts(root, (4,) if expected else (0,))
            source = (root / "src/lib.rs").read_text().splitlines()
            refused = root / "out/refused.txt"
            lines = re.findall(r"lib\.rs:(\d+):", refused.read_text()) if refused.exists() else []
            reported = [re.search(r"fn (\w+)", source[int(line) - 1]).group(1) for line in lines]
        good = verdict == "both pass" and sorted(reported) == sorted(expected)
        failed |= not good
        print(f"{'ok' if good else 'FAILED'}  {name}  {verdict} {why} reported: {reported}")
    sys.exit(failed)


if __name__ == "__main__":
    main()
