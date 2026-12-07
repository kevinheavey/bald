#!/usr/bin/env python3
"""Capture each large Mach-O link of a build, then run Apple ld unchanged.

Use it as the build's linker: `-fuse-ld=/abs/path/capture-macho-link.py`
(clang, rustc's `-C link-arg=`) or `-ld-path=` (swiftc). With CAPTURE_DIR set,
each link of an executable or dylib with at least CAPTURE_MIN_INPUTS (20)
copied inputs becomes CAPTURE_DIR/<output name>[-N]/:

  links/exe.args   the arguments, one per line, without -o; response files
                   and -filelist expanded
  links/orig.args  the same with the build's own input paths
  inputs/          a copy of every input outside Xcode, the SDK, Homebrew
                   and rustup, which the build may delete once the link
                   returns (rustc does)
  corpus.json      the output path

`scripts/artifacts.py pack-macho-capture` publishes such a directory and
`scripts/bench-macho-captures.py` replays it. A failed capture never breaks
the build; CAPTURE_TRACE=FILE logs every link's arguments.
"""
from __future__ import annotations

import json
import os
import shlex
import shutil
import sys
from pathlib import Path

REAL_LD = "/usr/bin/ld"
STABLE = ("/Applications/", "/Library/", "/usr/", "/System/", "/opt/homebrew/",
          os.path.expanduser("~/.rustup/"))
MIN_INPUTS = int(os.environ.get("CAPTURE_MIN_INPUTS", "20"))


def expand(args: list[str]) -> list[str]:
    """Inline response files and -filelist entries."""
    out = []
    index = 0
    while index < len(args):
        arg = args[index]
        if arg.startswith("@") and os.path.isfile(arg[1:]):
            out.extend(expand(shlex.split(Path(arg[1:]).read_text())))
        elif arg == "-filelist" and index + 1 < len(args):
            # -filelist FILE[,DIRECTORY]: one input per line, relative to DIRECTORY.
            listing, _, directory = args[index + 1].partition(",")
            out.extend(os.path.join(directory, line) if directory else line
                       for line in Path(listing).read_text().splitlines() if line)
            index += 1
        else:
            out.append(arg)
        index += 1
    return out


def capture(args: list[str]) -> None:
    if os.environ.get("CAPTURE_TRACE"):
        with open(os.environ["CAPTURE_TRACE"], "a") as log:
            log.write(json.dumps({"cwd": os.getcwd(), "argc": len(args),
                                  "start": args[:22], "tail": args[-12:]}) + "\n")
    root = os.environ.get("CAPTURE_DIR")
    if not root or "-o" not in args or "-r" in args:
        return
    output = args[args.index("-o") + 1]
    inputs = [arg for arg in args if os.path.isfile(arg) and not arg.startswith(STABLE)]
    if len(inputs) < MIN_INPUTS:
        return
    base = Path(root) / Path(output).name
    dest, number = base, 1
    while dest.exists():
        number += 1
        dest = Path(f"{base}-{number}")
    (dest / "inputs").mkdir(parents=True)
    (dest / "links").mkdir()
    copied, rewritten, skip = {}, [], False
    for arg in args:
        if skip:
            skip = False
        elif arg == "-o":
            skip = True
        elif arg == "-v":
            pass
        elif os.path.isfile(arg) and not arg.startswith(STABLE):
            source = os.path.abspath(arg)
            if source not in copied:
                target = dest / "inputs" / f"{len(copied)}-{Path(source).name}"
                shutil.copy2(source, target)
                copied[source] = str(target)
            rewritten.append(copied[source])
        else:
            rewritten.append(arg)
    (dest / "links" / "exe.args").write_text("\n".join(rewritten) + "\n")
    # Replays that recreate the build's own layout need the original paths
    # (rustc renames codegen-unit objects and its temporary directory every build).
    (dest / "links" / "orig.args").write_text("\n".join(args) + "\n")
    (dest / "corpus.json").write_text(json.dumps(
        {"hosted": False, "library": REAL_LD, "output": output}, indent=1))


def main() -> None:
    try:
        capture(expand(sys.argv[1:]))
    except Exception as error:  # never break the build
        print(f"capture-macho-link: {error}", file=sys.stderr)
    os.execv(REAL_LD, [REAL_LD, *sys.argv[1:]])


if __name__ == "__main__":
    main()
