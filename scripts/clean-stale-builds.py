#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Delete Cargo build units that a given build no longer uses.

Cargo keeps every build of a crate in its own `<profile>/build/<package>/<hash>/`
unit and never removes old ones. The hash changes with a crate's version,
features and dependencies, so a busy checkout collects many superseded units:
one long session left 34 GB in about 7,000 of them.

Fingerprints alone cannot tell a superseded unit from one that is current for
another build (the same crate under other dependency features), so this asks
Cargo: it runs the given Cargo command with `--message-format=json`, which
builds what is stale and reports every unit the command uses, fresh ones
included. In the profiles that command used, units it did not report and that
were not written in the last `--keep-hours` are stale. Other profiles are left
alone. A unit another command needs is rebuilt when that command next runs:
deleting costs time, never correctness.

Dry run by default: pass --delete to remove. Skips a profile while another
Cargo process holds its lock.

    # what the pre-commit clippy uses
    scripts/clean-stale-builds.py -- cargo clippy --release --workspace --all-targets
    # every test build, then delete the rest
    scripts/clean-stale-builds.py --delete -- cargo test --profile ci-test --workspace --no-run
"""

import argparse
import fcntl
import json
import shutil
import subprocess
import sys
import time
from pathlib import Path


def unit_of(path: str, root: Path) -> Path | None:
    """The `<profile>/build/<package>/<hash>` unit a reported path lies in."""
    try:
        parts = Path(path).resolve().relative_to(root).parts
    except ValueError:
        return None
    if len(parts) >= 4 and parts[1] == "build":
        return root.joinpath(*parts[:4])
    return None


def used_units(command: list[str], root: Path) -> tuple[set[Path], set[tuple[int, int]]]:
    """The units the command reported, and the inodes of the files it reported
    outside them: Cargo reports a binary at its copy in `<profile>/`, a hard
    link to the file in its unit."""
    process = subprocess.Popen([*command, "--message-format=json"], stdout=subprocess.PIPE, text=True)
    used = set()
    linked = set()
    for line in process.stdout:
        try:
            message = json.loads(line)
        except ValueError:
            continue
        paths = []
        if message.get("reason") == "compiler-artifact":
            paths = list(message.get("filenames") or []) + [message.get("executable") or ""]
        elif message.get("reason") == "build-script-executed":
            paths = [message.get("out_dir") or ""]
        for path in filter(None, paths):
            unit = unit_of(path, root)
            if unit is not None:
                used.add(unit)
            elif Path(path).exists():
                status = Path(path).stat()
                linked.add((status.st_dev, status.st_ino))
    if process.wait() != 0:
        sys.exit(f"clean-stale-builds: `{' '.join(command)}` failed; nothing removed")
    return used, linked


def holds(unit: Path, linked: set[tuple[int, int]]) -> bool:
    """Whether the unit holds a file the command reported through a link."""
    for entry in (unit / "out").glob("*"):
        status = entry.lstat()
        if (status.st_dev, status.st_ino) in linked:
            return True
    return False


def written(unit: Path) -> float:
    """When Cargo last built the unit."""
    stamps = [unit, unit / "fingerprint", unit / "fingerprint" / "invoked.timestamp"]
    return max(stamp.stat().st_mtime for stamp in stamps if stamp.exists())


def lock(profile: Path) -> list | None:
    """Hold the profile's Cargo locks; None if another Cargo process holds one."""
    held = []
    for name in (".cargo-lock", ".cargo-build-lock"):
        path = profile / name
        if not path.exists():
            continue
        handle = open(path, "a")
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            handle.close()
            for other in held:
                other.close()
            return None
        held.append(handle)
    return held


def size(path: Path) -> int:
    return sum(entry.lstat().st_size for entry in path.rglob("*") if entry.is_file() or entry.is_symlink())


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--delete", action="store_true", help="remove the stale units (default: report only)")
    parser.add_argument("--keep-hours", type=float, default=24, help="keep units built this recently (default 24)")
    parser.add_argument("--target-dir", default="target", type=Path, help="Cargo target directory (default: target)")
    parser.add_argument("command", nargs="+", help="the Cargo command whose units to keep, after --")
    args = parser.parse_args()

    root = args.target_dir.resolve()
    used, linked = used_units(args.command, root)
    profiles = sorted({unit.parents[2] for unit in used})
    if not profiles:
        sys.exit("clean-stale-builds: the command reported no build units; nothing removed")
    cutoff = time.time() - args.keep_hours * 3600
    for profile in profiles:
        locks = lock(profile)
        if locks is None:
            print(f"{profile}: another Cargo process is running here; skipped", file=sys.stderr)
            continue
        try:
            stale = [
                unit
                for unit in (profile / "build").glob("*/*")
                if unit.is_dir() and unit not in used and written(unit) < cutoff and not holds(unit, linked)
            ]
            freed = 0
            for unit in stale:
                freed += size(unit)
                if args.delete:
                    shutil.rmtree(unit, ignore_errors=True)
        finally:
            for handle in locks:
                handle.close()
        verb = "removed" if args.delete else "stale (rerun with --delete to remove)"
        print(f"{profile.relative_to(root.parent)}: {len(stale)} units {verb}, {freed / 2**30:.1f} GiB")
    return 0


if __name__ == "__main__":
    sys.exit(main())
