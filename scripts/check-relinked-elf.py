#!/usr/bin/env python3
"""Check a relinked x86-64 ELF file against its current inputs, for the relink fuzzer.

Set BALD_RELINK_FUZZ_CHECKER to this script and BALD_LEAN_BIN to the directory
with LinkReferenceCompare. The fuzzer passes the compiler command of the link, one
argument per line, in BALD_RELINK_FUZZ_COMMAND.
"""

import os
from pathlib import Path
import re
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
    return p.returncode


if __name__ == "__main__":
    sys.exit(main())
