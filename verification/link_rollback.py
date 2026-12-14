"""Run real Linux publication histories and check all observations with Lean."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="publication-") as directory:
        exe = Path(directory).resolve() / "probe"
        build_probe(HERE / "link_rollback_probe.rs", exe,
                    {"bald_output_io", "bald_output_stage", "bald_par"})
        rows = subprocess.check_output([exe, directory], env=dict(os.environ, RAYON_NUM_THREADS="1"), text=True)
        command = ["lean", "-DwarningAsError=true", "--run", HERE / "LinkRollbackReplay.lean"]
        subprocess.run(command, input=rows, text=True, check=True)


if __name__ == "__main__":
    main()
