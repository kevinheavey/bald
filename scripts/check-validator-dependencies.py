#!/usr/bin/env python3
"""Check that Bald and the bald-validate-* crates, which check its links, share no code.

This reads the resolved Cargo graph in both directions. The pinned clone scanner
also calls check_clones on fresh reports. This catches large literal copies
and flags structural matches for review. Generated code provenance and
independently written versions of the same algorithm still need review.
"""

from collections import deque
import json
from pathlib import Path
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
    if not others or not any(names[i] == "bald-validate-capture" for i in validators):
        raise ValueError("expected the Bald workspace including bald-validate-capture")

    # Use resolved IDs, not the name a manifest assigns to its dependency.
    # Include build dependencies and every target. A dev-only edge cannot
    # affect the programs themselves and may be used for differential tests.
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


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    data = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version=1", "--all-features"], cwd=root,
    )
    try:
        validators, others = check(json.loads(data))
    except (OSError, ValueError) as error:
        sys.exit(str(error))
    print(f"validator independence: {validators} validator crates, {others} other workspace crates, both directions OK")
