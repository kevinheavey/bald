#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Select Kani suites and mutation cases for a change, without running Cargo.

git diff --name-only --no-renames -z BASE HEAD | python3 scripts/kani-changes.py --base BASE

Report both ends of a move. A deleted file is attributed to its former
crate by path. If a whole crate disappeared, the new dependency graph
cannot describe its old consumers, so run everything.
"""

import argparse
from collections import Counter, defaultdict
from functools import partial
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tomllib

from kani import ROOT, balanced_shards, crate_groups, crates_with_proofs, mutation_groups


REPLAY = runpy.run_path(str(ROOT / "scripts/kani-mutations.py"))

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
    # The roadmap checker validates every link and claim on every push.
    # Existing evidence must stay intact. A new proof in a changed file
    # already runs with its whole suite, including any new replay cases.
    def rows(text):
        for line in text.splitlines():
            if re.match(r"^\| [A-Z]+\d+ \| ", line):
                row = re.sub(r"#L\d+\)", ")", line)
                fields = row.strip("|").split("|")
                if len(fields) != 6:
                    raise ValueError("unexpected roadmap row")
                key, tier, state, target, evidence, _ = (part.strip() for part in fields)
                links = set(evidence.split(" · ")) - {"—"}
                if len({link.partition("]")[0] for link in links}) != len(links):
                    raise ValueError("ambiguous harness name")
                yield key, (tier, state, target, links)

    try:
        old, new = dict(rows(before)), dict(rows(after))
    except ValueError:
        return paths
    if not old or old.keys() != new.keys():
        return paths
    for key, (tier, state, target, links) in old.items():
        new_tier, status, production, proofs = new[key]
        if (tier, target) != (new_tier, production) or not links <= proofs:
            return paths
        if state != status and not (state == "Open" and status == "Sufficient" and proofs - links):
            return paths
        for link in proofs - links:
            match = re.fullmatch(r"\[\w+\]\(\.\./(crates/[^)]+)\)", link)
            if not match or match[1] not in paths:
                return paths
    return [path for path in paths if path != "clanker-docs/kani-roadmap.md"]


def scope_catalog(paths, before, after, *, file, cases):
    # catalog() has validated the current rows and resolved each harness
    # to its proof file. Recheck that suite even for a catalog-only edit.
    # Keep the full sweep if a case disappears or changes ownership.
    def rows(text):
        header, _, body = text.partition("\n")
        return header, {line.partition("\t")[0]: line for line in body.rstrip("\n").split("\n") if line}

    header, old = rows(before)
    current, new = rows(after)
    if header != current or not old.keys() <= new.keys():
        return paths
    columns = header.split("\t").index("before")
    for name, row in old.items():
        if row.split("\t")[:columns] != new[name].split("\t")[:columns]:
            return paths
    changed = {name for name, row in new.items() if row != old.get(name)}
    if not changed:
        return paths
    proofs = {str(cases[name].proof) for name in changed}
    return [path for path in paths if path != file] + sorted(proofs)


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


def mutation_plan(cases, count):
    # Charge exclusive replays for all workers when packing runners.
    # With fewer than two independent shared groups the runner is serial.
    serial, _ = REPLAY["parallel_batches"](list(cases.values()))
    exclusive = {case.name for case in serial}
    groups = mutation_groups(cases.values())

    def duration(batch):
        return sum(seconds for seconds, _ in mutation_groups(batch))

    def elapsed(shard):
        # Simulate each worker taking the next whole harness when free.
        alone, groups = REPLAY["parallel_batches"]([cases[name] for name in shard])
        longest, _ = balanced_shards([(duration(group), group) for group in groups], REPLAY["MAX_WORKERS"])
        return duration(alone) + longest

    def pack(work):
        _, shards = balanced_shards(work, count)
        return max(map(elapsed, shards), default=0), shards

    # Weighting can still leave one worker idle behind a long baseline.
    # Keep the original packing if it finishes sooner.
    original = pack(groups)
    if not exclusive or len(exclusive) == len(cases) or count == 1:
        return original
    weighted = [(seconds * (REPLAY["MAX_WORKERS"] if names[0] in exclusive else 1), names)
                for seconds, names in groups]
    return min(original, pack(weighted), key=lambda plan: plan[0])


def matrix(selection, cases):
    selected = set(selection["mutations"])
    crates = crate_groups(selection["crates"])
    mutations = {name: case for name, case in cases.items() if name in selected}
    planners = {"crates": partial(balanced_shards, crates), "mutations": partial(mutation_plan, mutations)}
    counts = {kind: min(9, (len(selection[kind]) + per_job - 1) // per_job)
              for kind, per_job in (("crates", 6), ("mutations", 5))}
    if sum(counts.values()) == 18:
        # Large push batches can be nearly as expensive as full reviews.
        # Share the same runner budget according to the selected work.
        def split(n):
            return {"crates": planners["crates"](n), "mutations": planners["mutations"](18 - n)}

        plans = min((split(n) for n in range(1, 18)), key=lambda plan: max(t for t, _ in plan.values()))
    else:
        # Stay within two minutes of the fastest plan and no slower than
        # six suites or five mutations per runner.
        # Proof-only sweeps can use the same 18 runners as a full review.
        # Keep the two-minute allowance so small selections still share jobs.
        budget = 18 if not mutations else 9
        options = {kind: [plan(n) for n in range(1, min(budget, len(selection[kind])) + 1)]
                   for kind, plan in planners.items() if counts[kind]}
        best = max((min(seconds for seconds, _ in choices) for choices in options.values()), default=0)
        limit = min(best + 120, max(planners[kind](count)[0] for kind, count in counts.items()))
        plans = {kind: next(plan for plan in choices if plan[0] <= limit) for kind, choices in options.items()}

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
    # Without replays, a stale catalog must not stop the proofs.
    cases = {} if args.all and args.proofs_only else REPLAY["catalog"](ROOT)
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
            scopes = {
                "Cargo.toml": scope_workspace,
                "Cargo.lock": scope_lockfile,
                "scripts/kani-covers.toml": scope_covers,
                "clanker-docs/kani-roadmap.md": scope_roadmap,
            }
            for file in ("scripts/kani-mutations.tsv", "scripts/kani-compositions.tsv"):
                scopes[file] = partial(scope_catalog, file=file, cases=cases)
            for file, scope in scopes.items():
                if file not in paths or not (ROOT / file).is_file():
                    continue
                old = subprocess.run(["git", "cat-file", "blob", f"{args.base}:{file}"],
                                     cwd=ROOT, capture_output=True, text=True)
                if old.returncode:
                    print(f"No baseline for {file}. Checking everything.", file=sys.stderr)
                    break
                paths = scope(paths, old.stdout, (ROOT / file).read_text())
        selection = select(ROOT, paths, suites, cases)
    if args.proofs_only:
        selection["mutations"] = []
    result = matrix(selection, cases) if args.matrix else selection
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
