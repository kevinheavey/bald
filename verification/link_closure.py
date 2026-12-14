"""Compare the production movement index with the Lean object reader across revisions."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe
import link_closure_mir

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    args = parser.parse_args()
    link_closure_mir.check()
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work).resolve() / "probe"
        names = {"bald_elf_replace_inputs_tables", "bald_elf_replace_elf", "bald_par", "rustc_hash"}
        build_probe(HERE / "link_closure_probe.rs", exe, names)
        with args.manifest.open() as manifest:
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkClosureReplay.lean", exe, work],
                           stdin=manifest, check=True)


if __name__ == "__main__":
    main()
