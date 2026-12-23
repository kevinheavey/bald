#!/usr/bin/env python3
"""Hold Bald's incremental Mach-O links against the proved checkers.

Runs a short, fixed set of edit histories from the relink fuzzer
(crates/bald-test-support-relink-macho). After each edit the images that the
cached link leaves must pass MachoLinkImageMain and MachoLinkRuntimeMain and
match a fresh link's. scripts/README.md says how to run long histories.
"""

import os
from pathlib import Path
import subprocess
import sys

lean = Path(os.environ["LEAN_PATH"])
env = {**os.environ,
       "BALD_TEST_LINKER": str(Path(os.environ["BALD_DIR"], "ld64.lld")),
       "BALD_RELINK_FUZZ_CHECKER": os.pathsep.join(str(lean / f"MachoLink{name}Main") for name in ("Image", "Runtime")),
       # Step 43 of an x86-64 history from this seed found a bug.
       "BALD_RELINK_FUZZ_SEED": "3000",
       # These make most links full ones.
       "BALD_RELINK_FUZZ_SKIP": "--no-incremental,-export_dynamic,Order,CompileFlags"}
sys.exit(subprocess.run(["cargo", "test", "--quiet", "--locked", "-p", "bald-test-support-relink-macho",
                         "--test", "checked", "--", "--ignored", "--nocapture"], env=env).returncode)
