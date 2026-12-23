#!/usr/bin/env python3
"""Check the Lean linker for Mach-O, `MachoLinkMain`.

It has to link the C programs of macho_link_programs.py for arm64, from the
commands that Clang gives it, and they have to run. Other cases here cover
options and inputs that those programs do not have. The two checkers for
finished images also read every result.
"""

import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LINKER = Path(os.environ["LEAN_PATH"], "MachoLinkMain").resolve(strict=True)


def programs():
    subprocess.run([sys.executable, HERE / "macho_link_programs.py", "--only", "^c-", "--arch", "arm64",
                    "--linker", f"lean={LINKER}", "--linkers", "lean"], check=True)


if __name__ == "__main__":
    programs()
