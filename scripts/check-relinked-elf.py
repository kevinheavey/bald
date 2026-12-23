#!/usr/bin/env python3
"""Check a relinked x86-64 ELF file against its current inputs, for the relink fuzzer.

Set BALD_RELINK_FUZZ_CHECKER to this script and BALD_LEAN_BIN to the directory
with LinkReferenceCompare. The fuzzer passes the compiler command of the link, one
argument per line, in BALD_RELINK_FUZZ_COMMAND.

The image from before the last edit is checked too. If its program prints something
else than the current one, it has to be rejected.
"""

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"verification"))
from system_link import Bench


def main():
    image = Path(sys.argv[1]).resolve()
    command = os.environ["BALD_RELINK_FUZZ_COMMAND"].split("\n")
    with open(image, "rb") as f:
        header = f.read(20)
    # Other machines have no checker yet.
    if header[18:20] != b"\x3e\0":
        print("not checked")
        return 0
    tool = Path(os.environ["BALD_LEAN_BIN"])/"LinkReferenceCompare"
    # -z start-stop-gc has no effect without --gc-sections.
    if "-Wl,-zstart-stop-gc" in command and "-Wl,--gc-sections" in command:
        print("not checked")
        return 0
    # The first is for the driver, though GCC passes it on. The second only
    # changes the order of sections, which is not compared.
    unused = ("-fuse-ld=", "-Wl,--sort-section=", "-Wl,-zstart-stop-gc")
    words = []
    for word in command:
        if word.endswith("/fuzz.ld"):
            # Its other command, INSERT, only changes places.
            words += [f"-Wl,--defsym={name}={value}" for name, value in re.findall(r"^(\w+) = (\w+);$", Path(word).read_text(), re.M)]
        elif not word.startswith(unused):
            words.append(word)
    args = Bench.argv(None, *words)
    # The linkers choose archive members in a different order.
    if "-fuse-ld=lld" in command:
        args.insert(0, "--flavor=ld.lld")
    p = subprocess.run([tool, image, *args], text=True, capture_output=True)
    sys.stdout.write(p.stdout)
    sys.stderr.write(p.stderr)
    if p.returncode or image.parent.name != "live":
        return p.returncode
    # The program of the shared shape stays the same, and only its library changes.
    if image.name == "prog" and (image.parent/"libfuzz.so").exists():
        shutil.copy2(image, old_directory(image)/"prog")
        return 0
    return stale(image, tool, args)


def old_directory(image):
    old = image.parent.parent/"before"
    old.mkdir(exist_ok=True)
    return old


def stale(image, tool, args):
    """Check the image that the last call has kept against the current inputs."""
    old = old_directory(image)/image.name
    program = old.with_name("prog")
    if program.exists() and old.exists() and old.read_bytes() != image.read_bytes():
        outputs = [subprocess.run([path], capture_output=True, timeout=60) for path in (program, image.with_name("prog"))]
        before, now = ((p.returncode, p.stdout) for p in outputs)
        # The programs print the order of a table, which this option leaves open.
        shuffled = any("--shuffle-sections" in a for a in args)
        if before != now and not shuffled:
            p = subprocess.run([tool, old, *args], text=True, capture_output=True)
            if p.returncode == 0:
                print(f"accepted a stale file: {old} prints {before}, not {now}", file=sys.stderr)
                return 1
            print("rejected a stale file: " + p.stderr.strip())
    shutil.copy2(image, old)
    return 0


if __name__ == "__main__":
    sys.exit(main())
