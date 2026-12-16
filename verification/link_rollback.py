"""Run real Linux publication histories and check all observations with Lean."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe
from link_mapped_mir import check as check_mapped_mir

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

        check_mapped_mir()
        mapped = Path(directory).resolve() / "mapped"
        build_probe(HERE / "link_mapped_probe.rs", mapped,
                    {"bald_elf_replace_again", "bald_elf_replace_elf", "bald_elf_replace_state",
                     "bald_output_io", "bald_par", "memmap2"})
        rows = subprocess.check_output([mapped, directory], text=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkMappedReplay.lean"],
                       input=rows, text=True, check=True)


if __name__ == "__main__":
    main()
