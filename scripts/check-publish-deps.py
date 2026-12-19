#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Keep every publishable crate's published manifest publishable.

`cargo publish` keeps a dependency in the uploaded manifest when it has a
version: every normal and build dependency, and a dev-dependency declared
with one (a workspace entry with `version = ...`, or `.workspace = true`
pointing at such an entry). A path-only dev-dependency is stripped. So:

- A publishable crate may not keep a dependency on a crate marked
  `publish = false`: crates.io cannot resolve it, and scripts/publish-crate.py
  refuses to start. Declare such a dev-dependency path-only,
  `name = { path = "../name" }`, or give the workspace entry no version.
- Kept dependencies among publishable crates may not form a cycle (a
  dev-dependency back on a crate that depends on this one): neither crate
  can be uploaded first. Make the dev-dependency path-only.

Both stopped the crates.io publish four times in December 2026.
"""

import json
import subprocess
import sys
from pathlib import Path


def kept(dependency: dict) -> bool:
    """Whether `cargo publish` keeps this dependency in the uploaded manifest."""
    return dependency["kind"] in (None, "build") or dependency["req"] != "*"


def cycles(graph: dict[str, set[str]]) -> list[list[str]]:
    """Strongly connected components with more than one crate, iteratively."""
    index, low, on_stack, stack, found, counter = {}, {}, set(), [], [], 0
    for start in sorted(graph):
        if start in index:
            continue
        work = [(start, iter(sorted(graph[start])))]
        index[start] = low[start] = counter
        counter += 1
        stack.append(start)
        on_stack.add(start)
        while work:
            node, successors = work[-1]
            advanced = False
            for successor in successors:
                if successor not in index:
                    index[successor] = low[successor] = counter
                    counter += 1
                    stack.append(successor)
                    on_stack.add(successor)
                    work.append((successor, iter(sorted(graph[successor]))))
                    advanced = True
                    break
                if successor in on_stack:
                    low[node] = min(low[node], index[successor])
            if advanced:
                continue
            work.pop()
            if work:
                low[work[-1][0]] = min(low[work[-1][0]], low[node])
            if low[node] == index[node]:
                component = []
                while True:
                    member = stack.pop()
                    on_stack.discard(member)
                    component.append(member)
                    if member == node:
                        break
                if len(component) > 1:
                    found.append(sorted(component))
    return found


def main(root: Path | None = None) -> int:
    root = root if root is not None else Path(__file__).resolve().parent.parent
    result = subprocess.run(
        ["cargo", "metadata", "--offline", "--no-deps", "--format-version", "1"],
        cwd=root, capture_output=True, text=True,
    )
    if result.returncode != 0:
        print(result.stderr, file=sys.stderr)
        print("publish-deps: cargo metadata failed")
        return 1
    packages = {p["name"]: p for p in json.loads(result.stdout)["packages"]}
    publishable = {name for name, p in packages.items() if p.get("publish") != []}
    found = []
    graph = {name: set() for name in publishable}
    for name in sorted(publishable):
        for dependency in packages[name]["dependencies"]:
            other = dependency["name"]
            if other not in packages or not kept(dependency):
                continue
            kind = dependency["kind"] or "normal"
            if other not in publishable:
                found.append(f"{name}: keeps {kind} dependency {other} ({dependency['req']}), "
                             f"which has publish = false")
            else:
                graph[name].add(other)
    for component in cycles(graph):
        members = set(component)
        edges = [f"{a} -> {d['name']} ({d['kind'] or 'normal'})"
                 for a in component for d in packages[a]["dependencies"]
                 if d["name"] in members and kept(d)]
        found.append("publish cycle: " + ", ".join(sorted(edges)))
    for entry in found:
        print(entry)
    if found:
        print("publish-deps: make the dev-dependency path-only; see scripts/check-publish-deps.py")
        return 1
    print(f"publish-deps: OK ({len(publishable)} publishable crates)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
