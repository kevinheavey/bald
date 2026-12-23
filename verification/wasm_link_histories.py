#!/usr/bin/env python3
"""Hold Bald's incremental WebAssembly links against the proved checkers.

Runs a short, fixed set of edit histories from the relink fuzzer
(crates/bald-test-support-relink-wasm). After each edit the module that the
cached link leaves must pass WasmLinkValidMain and WasmLinkMeaningReplay, and do what
a fresh link's does. scripts/README.md says how to run long histories.
"""

import os
from pathlib import Path
import subprocess
import sys

env = {**os.environ,
       "BALD_TEST_LINKER": str(Path(os.environ["BALD_DIR"], "wasm-ld")),
       "BALD_RELINK_FUZZ_LEAN": os.environ["LEAN_PATH"]}
sys.exit(subprocess.run(["cargo", "test", "--quiet", "--locked", "-p", "bald-test-support-relink-wasm",
                         "--test", "checked", "--", "--ignored", "--nocapture"], env=env).returncode)
