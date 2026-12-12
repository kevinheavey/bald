"""Print tar exclusions for obsolete test executables in the CI build directory."""

import json
from pathlib import Path
import sys


def main() -> None:
    # Unix archives the worktree, Windows archives Cargo's separate build-dir.
    if len(sys.argv) > 1:
        base = Path(sys.argv[1])
        build = base / "ci-test/build"
    else:
        base = Path(".")
        build = Path("target/ci-test/build")
    root = build.resolve()
    active = set()
    for line in sys.stdin:
        message = json.loads(line)
        if message["reason"] != "compiler-artifact" or not message["profile"]["test"]:
            continue
        executable = message["executable"]
        if executable is None:
            continue
        # The pinned Cargo puts each executable in <package>/<unit>/out/.
        # Keep the full archive if a different layout is in use.
        path = Path(executable).resolve()
        if not path.is_relative_to(root):
            return
        parts = path.relative_to(root).parts
        if len(parts) != 4 or parts[2] != "out":
            return
        active.add(build.joinpath(*parts[:2]))

    if not active:
        return
    # These fingerprints identify leaf test executables. Keep libraries, build
    # script outputs and unfamiliar units even when Cargo did not report them.
    for marker in build.glob("*/*/fingerprint/test-*.json"):
        unit = marker.parent.parent
        if unit not in active:
            print(unit.relative_to(base).as_posix())


if __name__ == "__main__":
    main()
