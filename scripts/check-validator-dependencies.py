#!/usr/bin/env python3
"""Check the resolved Cargo graph in both directions across the validator boundary.

Pass --built VALIDATOR LINKER or --built-pe VALIDATOR LINKER immediately after cargo build on Linux to also
check direct source inclusions such as include! and include_bytes!. This
requires Cargo's default absolute dep-info paths. It trusts fresh Cargo output
and checks the first-party crate files recorded for those builds. The pinned clone scanner
also calls check_clones on fresh reports. This catches large literal copies
and flags structural matches for review. Generated code provenance and
independently written versions of the same algorithm still need review.
"""

import argparse
from collections import deque
import json
from pathlib import Path
import re
import subprocess
import sys


def validator(name):
    return name == "bald-validate" or name.startswith("bald-validate-")


def check(metadata):
    names = {p["id"]: p["name"] for p in metadata["packages"]}
    nodes = {p["id"]: p["deps"] for p in metadata["resolve"]["nodes"]}
    members = set(metadata["workspace_members"])

    validators = {i for i in members if validator(names[i])}
    others = members - validators
    if not others or not any(names[i] == "bald-validate" for i in validators):
        raise ValueError("expected the Bald workspace including bald-validate")

    # Use resolved IDs, not the name a manifest assigns to its dependency.
    # Include build dependencies and every target. A dev-only edge cannot
    # affect the standalone binary and may be used for differential tests.
    for roots, checking_validator in [(validators, True), (others, False)]:
        seen = set(roots)
        queue = deque([i] for i in sorted(roots))
        while queue:
            path = queue.popleft()
            for dep in nodes[path[-1]]:
                child = dep["pkg"]
                if child in seen or all(k["kind"] == "dev" for k in dep["dep_kinds"]):
                    continue
                seen.add(child)
                name = names[child]
                # Also catch an accidental crates.io dependency on a published
                # linker crate instead of its workspace copy.
                if child in members or name == "bald" or name.startswith("bald-"):
                    if validator(name) != checking_validator:
                        raise ValueError("forbidden Cargo dependency: " + " -> ".join(names[i] for i in [*path, child]))
                queue.append([*path, child])
    return len(validators), len(others)


def check_clones(root, report, rust):
    """Classify fresh jscpd findings. Shared fixtures and integration tests
    are allowed. Renamed pattern lists often match unrelated file formats.
    """
    sources = {p.relative_to(root) for pattern in ("*/src/**/*.rs", "*/build.rs")
               for p in (root / "crates").glob(pattern)}
    if ({validator(p.parts[1]) for p in sources} != {True, False}
            or rust["sources"] < len(sources) or rust["tokens"] <= 0):
        raise ValueError("insufficient Rust scan coverage for the validator boundary")
    findings = [row for row in report["findings"] if row["format"] == "rust"]
    if len(findings) != rust["clones"]:
        raise ValueError("incomplete Rust clone findings")
    review = []
    for row in findings:
        a, b = row["files"]
        left, right = Path(a["path"]), Path(b["path"])
        if any(p.is_absolute() or ".." in p.parts or not (root / p).is_file() for p in (left, right)):
            raise ValueError(f"unknown clone source: {left}, {right}")
        if left not in sources or right not in sources or validator(left.parts[1]) == validator(right.parts[1]):
            continue
        location = f"{left}:{a['start']} and {right}:{b['start']}"
        if row["kind"] == "exact":
            raise ValueError(f"exact clone across validator boundary: {location}")
        review.append(location)
    return review


def check_built(root, binary, package):
    # Cargo writes one Make rule next to each final executable, with
    # backslash-escaped spaces. Inspect that rule, not unrelated targets
    # or stale files found by globbing the whole build directory.
    dep_info = binary.with_suffix(".d")
    lines = dep_info.read_text(encoding="utf-8").splitlines()
    if len(lines) != 1 or ": " not in lines[0]:
        raise ValueError(f"unexpected Cargo dep-info format: {dep_info}")
    output, inputs = lines[0].split(": ", 1)
    if not binary.is_file() or Path(output.replace(r"\ ", " ")).resolve() != binary.resolve():
        raise ValueError(f"wrong Cargo dep-info output for {binary}")
    crates = (root / "crates").resolve()
    main = crates / package / "src/main.rs"
    sources = set()
    for raw in re.split(r"(?<!\\) ", inputs):
        path = Path(raw.replace(r"\ ", " "))
        if not path.is_absolute():
            raise ValueError(f"expected absolute Cargo dep-info path: {raw!r}")
        path = path.resolve(strict=True)
        if path != crates and path.is_relative_to(crates):
            owner = path.relative_to(crates).parts[0]
            if validator(owner) != validator(package):
                raise ValueError(f"forbidden compiled input: {package} -> {path.relative_to(crates)}")
            sources.add(path)
    if main not in sources:
        raise ValueError(f"expected {main} in {dep_info}")
    return len(sources)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--built", type=Path, nargs=2, metavar=("VALIDATOR", "LINKER"))
    parser.add_argument("--built-pe", type=Path, nargs=2, metavar=("VALIDATOR", "LINKER"))
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    data = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version=1", "--all-features"], cwd=root,
    )
    try:
        validators, others = check(json.loads(data))
        for binaries, packages in [(args.built, ("bald-validate", "bald-elf")),
                                   (args.built_pe, ("bald-validate-pe", "bald-pe"))]:
            for binary, package in zip(binaries or [], packages):
                count = check_built(root, binary, package)
                print(f"{package}: {count} first-party build inputs checked")
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    print(f"validator independence: {validators} validator crates, {others} other workspace crates, both directions OK")
