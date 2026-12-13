#!/usr/bin/env python3
"""Check the resolved Cargo graph in both directions across the validator boundary."""

from collections import deque
import json
from pathlib import Path
import subprocess
import sys


def check(metadata):
    names = {p["id"]: p["name"] for p in metadata["packages"]}
    nodes = {p["id"]: p["deps"] for p in metadata["resolve"]["nodes"]}
    members = set(metadata["workspace_members"])

    def validator(name):
        return name == "bald-validate" or name.startswith("bald-validate-")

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


if __name__ == "__main__":
    data = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version=1", "--all-features"],
        cwd=Path(__file__).resolve().parents[1],
    )
    try:
        validators, others = check(json.loads(data))
    except ValueError as error:
        sys.exit(str(error))
    print(f"validator independence: {validators} validator crates, {others} other workspace crates, both directions OK")
