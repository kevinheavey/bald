#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Select Kani suites and mutation cases for a change, without running Cargo.

git diff --name-only --no-renames -z BASE HEAD | python3 scripts/kani-changes.py --base BASE

Report both ends of a move. A deleted file is attributed to its former
crate by path. If a whole crate disappeared, the new dependency graph
cannot describe its old consumers, so run everything.
"""

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tomllib

from kani import ROOT, balanced_shards, crate_groups, crates_with_proofs, mutation_groups


GLOBAL_FILES = {
    "Cargo.toml", "Cargo.lock", "rust-toolchain", "rust-toolchain.toml", ".python-version", "uv.toml",
    "scripts/static_elf_verification.py", "scripts/check-kani-roadmap.py",
    "scripts/test_kani_changes.py", "scripts/test_kani_mutations.py", "clanker-docs/kani-roadmap.md",
}
GLOBAL_PREFIXES = (".cargo/", "third-party/", "scripts/kani", ".github/workflows/kani", ".github/actions/pinned-ubuntu/")


def affected_crates(root, changed):
    # The workspace uses crates/* and shares path dependencies via
    # workspace.dependencies. Follow paths, including renamed packages,
    # without requiring a Rust toolchain in the job that decides the matrix.
    shared = tomllib.loads((root / "Cargo.toml").read_text())["workspace"].get("dependencies", {})
    users = defaultdict(set)
    tests = defaultdict(set)
    for manifest in (root / "crates").glob("*/Cargo.toml"):
        package = tomllib.loads(manifest.read_text())
        directory = manifest.parent
        for table in (package, *package.get("target", {}).values()):
            for kind in ("dependencies", "build-dependencies", "dev-dependencies"):
                for name, dep in table.get(kind, {}).items():
                    base = directory
                    if isinstance(dep, dict) and dep.get("workspace"):
                        dep = shared[name]
                        base = root
                    if isinstance(dep, dict) and "path" in dep:
                        dependency = (base / dep["path"]).resolve().name
                        graph = tests if kind == "dev-dependencies" else users
                        graph[dependency].add(directory.name)

    affected = set(changed)
    pending = list(changed)
    while pending:
        for consumer in users[pending.pop()] - affected:
            affected.add(consumer)
            pending.append(consumer)
    # Dev dependencies are used by the package's own tests only. They do
    # not become dependencies of the library linked into another suite.
    return affected | {consumer for name in affected for consumer in tests[name]}


def select(root, paths, suites, cases):
    changed = set()
    for path in paths:
        if path == "scripts/kani-timings.toml":
            continue
        if path in GLOBAL_FILES or path.startswith(GLOBAL_PREFIXES):
            break
        if path.startswith("crates/"):
            crate = path.split("/", 2)[1]
            if not (root / "crates" / crate / "Cargo.toml").is_file():
                break
            changed.add(crate)
    else:
        affected = affected_crates(root, changed) if changed else set()
        # Some production edits are exercised by a proof in another crate.
        # Treat the catalog link itself as an edge, even for included code.
        affected |= {case.proof.parts[1] for case in cases.values() if case.source.parts[1] in affected}
        return {
            "crates": sorted(affected.intersection(suites)),
            "mutations": sorted(name for name, case in cases.items() if case.proof.parts[1] in affected),
        }
    return {"crates": sorted(suites), "mutations": sorted(cases)}


def changed_manifests(paths):
    return {path.split("/")[1] for path in paths
            if path.startswith("crates/") and path.count("/") == 2 and path.endswith("/Cargo.toml")}


def scope_workspace(paths, before, after):
    # Registering a local crate or bumping its version also changes its
    # manifest. The new graph already follows every consumer of that path.
    old, new = tomllib.loads(before), tomllib.loads(after)
    previous = old["workspace"].get("dependencies", {})
    current = new["workspace"].get("dependencies", {})
    scoped = False
    for name in changed_manifests(paths):
        dep, updated = previous.get(name), current.get(name)
        if name not in previous and isinstance(updated, dict) and set(updated) == {"path", "version"}:
            if updated["path"] == f"crates/{name}" and isinstance(updated["version"], str):
                del current[name]
                scoped = True
            continue
        if not isinstance(dep, dict) or not isinstance(updated, dict):
            continue
        if dep.get("path") != f"crates/{name}" or dep.get("package", name) != name:
            continue
        if not isinstance(dep.get("version"), str) or not isinstance(updated.get("version"), str):
            continue
        if dep["version"] != updated["version"]:
            dep["version"] = updated["version"]
            scoped = True
    # Python equates true and 1, but Cargo distinguishes them (e.g. profile
    # debug levels). Treat table reordering conservatively as a global edit.
    if scoped and repr(old) == repr(new):
        return [path for path in paths if path != "Cargo.toml"]
    return paths


def scope_lockfile(paths, before, after):
    # A manifest edit already checks the package and its consumers. Only
    # discount the corresponding local entries. Keep the global fallback
    # for registry, git, vendored, indirect and lockfile format changes.
    manifests = changed_manifests(paths)

    def unrelated(lock):
        data = tomllib.loads(lock)
        data["package"] = [p for p in data["package"] if "source" in p or p["name"] not in manifests]
        return data

    if manifests and unrelated(before) == unrelated(after):
        return [path for path in paths if path != "Cargo.lock"]
    return paths


def scope_roadmap(paths, before, after):
    # The catalog uses the proof paths and harness names. The roadmap
    # checker validates line numbers on every push, even for an empty matrix.
    def strip_lines(text):
        return re.split(r"#L[0-9]+\)", text)

    if strip_lines(before) == strip_lines(after):
        return [path for path in paths if path != "clanker-docs/kani-roadmap.md"]
    return paths


def scope_covers(paths, before, after):
    # Each table applies to one proof suite. A source edit in that crate
    # already schedules the entire suite with its new witness requirements.
    old, new = tomllib.loads(before), tomllib.loads(after)
    touched = {path.split("/")[1] for path in paths if path.startswith("crates/")}
    changed = {crate for crate, table in new.items() if table != old.get(crate)}
    if old.keys() <= new.keys() and changed <= touched:
        return [path for path in paths if path != "scripts/kani-covers.toml"]
    return paths


def changed_paths(raw):
    if raw and not raw.endswith(b"\0"):
        raise SystemExit("expected NUL-terminated paths from git diff -z")
    return [os.fsdecode(path) for path in raw.split(b"\0") if path]


def batch_paths(root, base):
    """Include reverted changes and both sides of renames across coalesced pushes."""
    if not re.fullmatch(r"[0-9a-f]{40}", base):
        return None
    # A missing baseline, force-push, or rerun of an already checked
    # revision calls for a full sweep. Never trust a truncated range.
    history = subprocess.check_output(["git", "rev-list", "--first-parent", "--max-count=129", "HEAD"],
                                      cwd=root, text=True).splitlines()
    if base not in history[1:]:
        return None
    raw = subprocess.check_output(["git", "log", "--first-parent", "--diff-merges=first-parent",
                                   "--format=", "--name-only", "--no-renames", "-z", f"{base}..HEAD"], cwd=root)
    return sorted(set(changed_paths(raw)))


def matrix(selection, cases):
    selected = set(selection["mutations"])
    groups = {
        "crates": crate_groups(selection["crates"]),
        "mutations": mutation_groups(case for name, case in cases.items() if name in selected),
    }
    # Keep the 9 + 9 split for full runs. For smaller selections, use the
    # time estimate for six suites or five mutations per job as a ceiling.
    counts = {kind: min(9, (len(selection[kind]) + per_job - 1) // per_job)
              for kind, per_job in (("crates", 6), ("mutations", 5))}
    plans = {kind: balanced_shards(work, counts[kind]) for kind, work in groups.items()}
    if sum(counts.values()) < 18:
        # Proofs and mutations run concurrently. Choose the fewest runners
        # within two minutes of the fastest plan (setup alone takes about
        # a minute), without raising the estimate for the slowest job.
        options = {kind: [balanced_shards(work, n) for n in range(1, min(9, len(work)) + 1)]
                   for kind, work in groups.items() if work}
        best = max((min(seconds for seconds, _ in choices) for choices in options.values()), default=0)
        limit = min(best + 120, max(seconds for seconds, _ in plans.values()))
        for kind, choices in options.items():
            plans[kind] = next(plan for plan in choices if plan[0] <= limit)

    jobs = []
    for kind, (_, shards) in plans.items():
        if Counter(name for shard in shards for name in shard) != Counter(selection[kind]):
            raise ValueError(f"incomplete or overlapping {kind} shards")
        for index, targets in enumerate(shards, 1):
            jobs.append({"kind": kind, "index": index, "targets": " ".join(targets)})
    return {"include": jobs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--since-green", metavar="SHA", help="batch all main pushes since a successful revision")
    mode.add_argument("--base", help="commit at the base of the supplied diff")
    parser.add_argument("--matrix", action="store_true", help="emit the Actions job matrix")
    mode.add_argument("--all", action="store_true", help="select the whole repository without reading stdin")
    parser.add_argument("--proofs-only", action="store_true", help="omit mutation replays")
    args = parser.parse_args()
    mutations = runpy.run_path(str(ROOT / "scripts/kani-mutations.py"))
    cases = mutations["catalog"](ROOT)
    suites = crates_with_proofs()
    if args.since_green is not None:
        args.base = args.since_green
        paths = batch_paths(ROOT, args.base)
        if paths is None:
            print("No prior successful push in checkout history. Checking everything.", file=sys.stderr)
        else:
            print(f"Checking {len(paths)} paths touched since {args.base}.", file=sys.stderr)
    else:
        paths = None if args.all else changed_paths(sys.stdin.buffer.read())
    if paths is None:
        selection = {"crates": suites, "mutations": sorted(cases)}
    else:
        if args.base:
            for file, scope in (("Cargo.toml", scope_workspace), ("Cargo.lock", scope_lockfile),
                                ("scripts/kani-covers.toml", scope_covers),
                                ("clanker-docs/kani-roadmap.md", scope_roadmap)):
                if file not in paths or not (ROOT / file).is_file():
                    continue
                old = subprocess.run(["git", "cat-file", "blob", f"{args.base}:{file}"],
                                     cwd=ROOT, stdout=subprocess.PIPE, text=True)
                if old.returncode == 0:
                    paths = scope(paths, old.stdout, (ROOT / file).read_text())
        selection = select(ROOT, paths, suites, cases)
    if args.proofs_only:
        selection["mutations"] = []
    result = matrix(selection, cases) if args.matrix else selection
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
