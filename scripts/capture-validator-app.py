#!/usr/bin/env python3
"""Run one trusted compiler capture and seal the resulting final link.

The input pin covers the compiler record only. This creates a *new* link
using the current SDK. Only link_snapshot seals the files it observes.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import bench_exec
from script_support import load_script, sha256_file

apps = load_script("bench-captured-apps.py")


def freeze(path, expected, driver, snapshot, destination):
    driver = driver.absolute()  # Preserve the selected linker's argv[0].
    snapshot = snapshot.resolve(strict=True)
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"destination exists: {destination}")
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("compiler record SHA-256 mismatch")
    capture = json.loads(data)
    if capture.get("schema") != apps.CAPTURE_SCHEMA or capture.get("link") is not True:
        raise ValueError("expected a compiler final-link record")
    if apps.compiles_source(capture):
        raise ValueError("expected a link-only capture with prebuilt inputs")

    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        root = Path(tmp)
        frozen = root / "frozen"
        with tempfile.TemporaryDirectory(dir=root) as work:
            probe = Path(work)
            wrapper = probe / "ld"
            wrapper.write_text('#!/bin/sh\nexec "$PY" "$RECORDER" "$@"\n')
            wrapper.chmod(0o700)
            # Freeze before the compiler removes any temporary files. Unlike
            # the benchmark probe we need to keep the actual linked image.
            take = probe / "take"
            take.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$FROZEN" "$DRIVER" "$@" >"$PIN"\n')
            take.chmod(0o700)
            output = probe / "app"
            command, cwd = apps.compiler_command(capture, probe, output)
            environment = apps.controlled_environment()
            environment.update(PY=sys.executable, RECORDER=str(apps.LINKER_CAPTURE_SHIM.resolve()),
                               SNAPSHOT=str(snapshot), FROZEN=str(frozen), DRIVER=str(driver), PIN=str(probe / "pin"),
                               BALD_CAPTURE_LINKER_REAL=str(take), BALD_CAPTURE_LINKER_RECORD_DIR=str(probe))
            _, code, drained, diagnostic = bench_exec.run(command, cwd=cwd, environment=environment)
            if code or not drained:
                raise RuntimeError(f"compiler probe failed ({code}): {diagnostic}")
            records = list(probe.glob("linker-*.json"))
            if len(records) != 1:
                raise ValueError(f"expected exactly one final link, found {len(records)}")
            record = json.loads(records[0].read_bytes())
            manifest = json.loads((frozen / "manifest.json").read_bytes())
            if (manifest["record"] != record or manifest["driver"] != str(driver)
                    or manifest["output_sha256"] != sha256_file(output)):
                raise ValueError("snapshot disagrees with compiler probe")
            pin = (probe / "pin").read_text().strip()
        moved = root / "moved"
        frozen.rename(moved)
        subprocess.run([snapshot, "replay", moved, pin], stdout=subprocess.DEVNULL, check=True, timeout=120)
        moved.rename(destination)
        return pin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler-capture", type=Path, required=True, help="trusted route-capture-compiler.py record")
    parser.add_argument("--pin", required=True, help="separately preserved SHA-256 of that compiler record")
    parser.add_argument("--driver", type=Path, required=True, help="linker path with the intended basename")
    parser.add_argument("--snapshot", type=Path, required=True, help="link_snapshot example binary")
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    try:
        print(freeze(args.compiler_capture, args.pin, args.driver, args.snapshot, args.destination))
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"blocked: {error}")


if __name__ == "__main__":
    main()
