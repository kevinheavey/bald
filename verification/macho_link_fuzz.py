#!/usr/bin/env python3
"""Fuzz Bald's Mach-O options for a fixed set of seeds, about ten seconds.

See clanker-docs/macho-fuzzing.md. To run other seeds, call
scripts/fuzz-macho-options.py."""

import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.exit(subprocess.call(["uv", "run", "--quiet", "--script", ROOT / "scripts/fuzz-macho-options.py",
                          "--checkers", os.environ["LEAN_PATH"], "--bald", Path(os.environ["BALD_DIR"], "ld64.lld"),
                          "--count", "80"]))
