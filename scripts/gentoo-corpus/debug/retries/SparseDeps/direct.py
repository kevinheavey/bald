#!/usr/bin/python3
"""Expose every member of local --whole-archive libraries to the pilot shim."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def expand(args, work, scratch):
    whole = False
    for index, arg in enumerate(args):
        if arg in ("--whole-archive", "--no-whole-archive"):
            whole = arg == "--whole-archive"
        if not (whole and arg.endswith(".a")):
            yield arg
            continue
        archive = Path(arg).resolve(strict=True)
        if not archive.is_relative_to(work):
            yield arg
            continue
        members = subprocess.check_output(["ar", "t", archive], text=True).splitlines()
        if len(set(members)) != len(members) or not all(
                Path(m).name == m and m.endswith(".o") for m in members):
            raise ValueError(f"unexpected members in {archive}")
        dest = scratch / str(index)
        dest.mkdir()
        subprocess.run(["ar", "x", archive], cwd=dest, check=True)
        print(f"SparseDeps: linking {len(members)} members of {arg} directly", file=sys.stderr)
        for member in members:
            yield str(dest / member)


if __name__ == "__main__":
    shim = "/seed/" + Path(sys.argv[0]).name
    args = sys.argv[1:]
    if os.getenv("EBUILD_PHASE") != "compile" or "--whole-archive" not in args:
        os.execv(shim, [shim, *args])
    work = Path(os.environ["WORKDIR"]).resolve(strict=True)
    with tempfile.TemporaryDirectory(dir=work, prefix="direct-") as tmp:
        sys.exit(subprocess.call([shim, *expand(args, work, Path(tmp))]))
