"""Verify x86-64 ET_REL TLS uses against their linked consumer images."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from dyn_flow_file import build
from relr_encode_mir import ROOT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    # Include executables that relax imported TLSDESC into initial-exec.
    cases = [
        (1, False, False, False, 0),
        (63, False, False, False, 0),
        (64, False, False, False, 0),
        (65, True, False, False, 1),
        (5, True, True, True, 0),
        (65, True, True, False, 1),
        (5, False, True, True, 0),
        (65, False, True, False, 0),
    ]
    with tempfile.TemporaryDirectory() as work:
        dirs = []
        for i, options in enumerate(cases):
            path = Path(work) / str(i)
            path.mkdir()
            dirs.append(path)
            build(args.linker.resolve(), path, *options)
        # Only binary files cross this boundary. No readelf or trace inputs.
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynFlowInputReplay.lean", *dirs], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
