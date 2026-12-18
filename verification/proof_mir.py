"""Read fresh development MIR from this proof run or ask Cargo for it."""
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]


def check(condition, why):
    if not condition:
        raise ValueError(why)


def emit_mir(package, path):
    if directory := os.environ.get("BALD_MIR_DIR"):
        files = list(Path(directory).glob(f"{package}.*.mir"))
        if len(files) == 1:
            shutil.copyfile(files[0], path)
            return
    # A warm build can skip rustc, or build both host and target copies.
    # Standalone checks also need a fresh per-package compilation.
    subprocess.run(["cargo", "rustc", "--locked", "--lib", "-p", package,
                    "--", f"--emit=mir={path}"], cwd=Path(__file__).resolve().parents[1], check=True)


if __name__ == "__main__":
    package, output = sys.argv[1:]
    emit_mir(package, output)
