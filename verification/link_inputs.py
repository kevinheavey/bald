"""Compare production static input expansion with Lean on the recorded invocations."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import build_probe

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        exe = root / "ld.lld"
        build_probe(HERE / "link_inputs_probe.rs", exe, {
            "bald_response", "bald_args", "bald_args_elf", "bald_args_incremental", "bald_par",
            "bald_elf_driver_inputs", "bald_input_format", "bald_input_load", "bald_input_storage",
            "bald_input_types", "bald_script_expr",
        })
        with args.manifest.open() as manifest:
            subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "LinkInputsReplay.lean", exe, root],
                           stdin=manifest, check=True)


if __name__ == "__main__":
    main()
