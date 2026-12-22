"""Stands in for `wasm-ld`: save the command and its inputs, then link.

    record.py DIRECTORY LINKER [ARGUMENT...]

Each link gets the next `link-N` directory in DIRECTORY.
"""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main(where, linker, *args):
    if any(a.startswith("@") for a in args):
        sys.exit("the recorder does not read response files")
    n = 0
    while (place := Path(where, f"link-{n}")).exists():
        n += 1
    place.mkdir()
    saved, output = [], None
    rest = iter(args)
    for a in rest:
        if a == "-o":
            # Linkers write the output's name into the module.
            output = next(rest)
            saved += ["-o", os.path.basename(output)]
        elif a.startswith("-L") and len(a) > 2:
            saved.append("-L" + os.path.abspath(a[2:]))
        elif not a.startswith("-") and os.path.isfile(a):
            saved.append(copy(a, place, len(saved)))
        else:
            saved.append(a)
    (place / "command.json").write_text(json.dumps(saved, indent=1) + "\n")
    code = subprocess.run([linker, *args]).returncode
    if output and os.path.isfile(output):
        shutil.copyfile(output, place / os.path.basename(output))
    sys.exit(code)


def copy(source, place, position):
    """Copy an input and return its name from inside `place`."""
    with open(source, "rb") as f:
        # A thin archive only names its members, relative to itself.
        if f.read(8) == b"!<thin>\n":
            return os.path.abspath(source)
    name = os.path.basename(source)
    if (place / name).exists():
        name = f"{position}-{name}"
    try:
        os.link(source, place / name)
    except OSError:
        shutil.copyfile(source, place / name)
    return name


if __name__ == "__main__":
    main(*sys.argv[1:])
