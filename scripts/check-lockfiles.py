#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Keep the committed lockfiles in step with the manifests.

fuzz/ is outside the workspace, so nothing that builds the workspace updates
its lockfile. A new dependency or version of a crate it uses leaves the file
stale, and Coverage-guided fuzzing stopped on that before fuzzing anything.
"""

import subprocess
import sys
from pathlib import Path

MANIFESTS = ("Cargo.toml", "fuzz/Cargo.toml")


def main(root: Path | None = None) -> int:
    root = root if root is not None else Path(__file__).resolve().parent.parent
    failed = False
    for manifest in MANIFESTS:
        command = ["cargo", "metadata", "--manifest-path", manifest, "--format-version", "1"]
        result = subprocess.run([*command, "--locked"], cwd=root, stdout=subprocess.DEVNULL,
                                stderr=subprocess.PIPE, text=True)
        if result.returncode:
            failed = True
            print(result.stderr, file=sys.stderr)
            print(f"lockfiles: if {manifest.replace('.toml', '.lock')} is stale, update it with "
                  f"`{' '.join(command)} >/dev/null`")
    if not failed:
        print(f"lockfiles: OK ({len(MANIFESTS)} lockfiles)")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
