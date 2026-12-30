#!/usr/bin/env python3
"""Check staged additions/edits to verification/*.lean against HEAD.

Stage all changes and run python3 scripts/check-lean-incremental.py. Use only a
trusted, dedicated BALD_LEAN_MODULES directory (as for compile-lean.py), or
leave it unset. Only unchanged prerequisites may use that cache. This local
check does not replace any gate, uncached audit, translation or replay.
"""

import argparse
from contextlib import chdir
from graphlib import TopologicalSorter
from io import BytesIO
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
COMPILER = ROOT / "scripts/compile-lean.py"
MODULE = r"[A-Za-z_][A-Za-z_0-9]*"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def candidate():
    result = subprocess.check_output(["scripts/check-integration-tree.sh"], cwd=ROOT, text=True)
    if git("ls-files", "--others", "-z", ":(glob)verification/*.lean"):
        raise ValueError("untracked Lean sources (including ignored files)")
    return git("rev-parse", "HEAD"), result.split()[-1]


def changed_modules(head, tree):
    changes = git("diff", "--no-renames", "--name-status", "-z", head, tree)
    if not changes:
        raise ValueError("no staged changes")
    fields = changes.rstrip("\0").split("\0")
    changed = set()
    for status, path in zip(fields[::2], fields[1::2], strict=True):
        match = re.fullmatch(rf"verification/({MODULE})\.lean", path)
        if not match or status not in {"A", "M"}:
            raise ValueError(f"unsupported staged change {status} {path}")
        changed.add(match[1])
    return changed


def snapshot(tree, directory):
    # Read immutable blobs, without worktree filters or ambient .olean files.
    files = {}
    for entry in git("ls-tree", "-z", f"{tree}:verification").rstrip("\0").split("\0"):
        info, name = entry.split("\t", 1)
        if name.endswith(".lean"):
            mode, _, oid = info.split()
            if mode != "100644" or not re.fullmatch(rf"{MODULE}\.lean", name):
                raise ValueError(f"unsupported Lean source {name!r}")
            files[name] = oid
    blobs = subprocess.run(["git", "cat-file", "--batch"], cwd=ROOT, check=True,
                           input="".join(f"{oid}\n" for oid in files.values()).encode(),
                           stdout=subprocess.PIPE).stdout
    stream = BytesIO(blobs)
    for name, oid in files.items():
        actual, kind, size = stream.readline().decode().split()
        if actual != oid or kind != "blob":
            raise ValueError(f"missing staged blob for {name}")
        (directory / name).write_bytes(stream.read(int(size)))
        if stream.read(1) != b"\n":
            raise ValueError(f"incomplete staged blob for {name}")
    return {name[:-5] for name in files}


def imports(names, env):
    ordered = sorted(names)
    raw = subprocess.check_output(["lean", "--deps-json", *(f"{n}.lean" for n in ordered)], env=env)
    read_source = runpy.run_path(str(COMPILER))["read_source"]
    graph = {}
    for name, row in zip(ordered, json.loads(raw)["imports"], strict=True):
        if row["errors"] or row["result"]["isModule"]:
            raise ValueError(f"unsupported header in {name}: {row['errors']}")
        deps = {item["module"] for item in row["result"]["imports"]}
        # The scheduler and cache must see precisely the same local edges.
        if deps & names != read_source(name)[1] & names:
            raise ValueError(f"unsupported imports in {name}")
        graph[name] = deps
    return graph


# The driver verifiers own these sources and their mode-specific audits.
# In particular CommandInitTypes also needs ArgsPeGnu and NativeArgv from
# the pinned Aeneas translation. An ambient .lean or .olean is insufficient.
COMMAND_INIT = {"DriverCommandInit" + suffix for suffix in
                ("Mir", "ChrootMir", "SlashMir", "EmulationMir")} | {"ArgsPeGnu", "NativeArgv"}
EAGER = {"DriverEagerPopulationMir"}
GENERATED = COMMAND_INIT | EAGER


def generated_error(missing, fresh, order, graph):
    lines = ["Generated imports cannot be checked incrementally:"]
    for name, dep in sorted(missing):
        lines.append(f"  {name} needs {dep}")
    modules = {dep for _, dep in missing}
    lines.extend([
        "Use a clean checkout of the printed staged tree on a native 64-bit host.",
        "Run from the repository root with pinned tools and fresh outputs.",
        "The driver verifiers run both dev overflow/debug modes (true and false).",
        "unset BALD_MIR_DIR BALD_LEAN_MODULES BALD_LEAN_OBJECTS LEAN_PATH CARGO_BUILD_TARGET",
        "set -e",
        "scripts/check-lean-version.sh",
    ])
    covered = set()
    if modules & COMMAND_INIT:
        lines.append('scripts/setup-aeneas.sh "$HOME/aeneas"  # if not already built at the pin')
    lines.extend(['CARGO_TARGET_DIR="$(mktemp -d)"', 'export CARGO_TARGET_DIR'])
    if modules & COMMAND_INIT:
        lines.append('python3 verification/driver_command_init.py "$HOME/aeneas"')
        covered.update("DriverCommandInit" + suffix for suffix in
                       ("", "Controls", "Types", "Chroot", "Slash", "Emulation", "Words"))
    if modules & EAGER:
        lines.append("python3 verification/driver_eager_population.py")
        covered.update("DriverEagerPopulation" + suffix for suffix in ("", "Controls", "Intake", "Types"))
        covered.update(("DriverOrderedLoad", "DriverOrderedLoadControls"))

    # Only standalone leaves need naming with --deps. Never imply that
    # a new consumer of generated code is covered by an existing replay.
    blocked = modules.copy()
    standalone = fresh.copy()
    for name in order:
        if graph[name] & blocked:
            blocked.add(name)
            standalone.discard(name)
    leaves = standalone.copy()
    for name in standalone:
        leaves.difference_update(graph[name])
    if leaves:
        lines.append('(cd verification && LEAN_PATH="$(mktemp -d)" python3 ../scripts/compile-lean.py --deps '
                     + " ".join(sorted(leaves)) + ")")
    extra = (blocked & fresh) - covered
    if extra:
        lines.append("Also verify these consumers against both fresh generated outputs: " + " ".join(sorted(extra)))
    lines.append("Separate gates and all other relevant replays still apply")
    return ValueError("\n".join(lines))


def plan(changed, graph, library):
    # Removing an edge edits its importer, which is itself a fresh root.
    # Deletions and renames were rejected, so the candidate graph suffices.
    if graph.keys() & GENERATED:
        raise ValueError("do not stage generated sources: " + " ".join(sorted(graph.keys() & GENERATED)))
    local = {name: deps & graph.keys() for name, deps in graph.items()}
    order = list(TopologicalSorter(local).static_order())
    fresh = changed.copy()
    for name in order:
        if local[name] & fresh:
            fresh.add(name)
    # These reverse edges cross untracked generated sources.
    missing = set()
    for driver in ("DriverCommandInit", "DriverEagerPopulation"):
        if driver + "Types" in fresh:
            missing.add((driver, driver + "Mir"))
    needed = fresh.copy()
    for name in reversed(order):
        if name in needed:
            needed.update(local[name])
            for dep in graph[name] - local[name]:
                if dep in GENERATED:
                    missing.add((name, dep))
                    continue
                if not (re.fullmatch(rf"(Init|Lean|Std)(\.{MODULE})*", dep)
                        and library.joinpath(*dep.split(".")).with_suffix(".olean").is_file()):
                    raise ValueError(f"{name} needs missing or external module {dep}")
    if missing:
        raise generated_error(missing, fresh, order, graph)
    return needed - fresh, fresh


def check():
    head, tree = candidate()
    changed = changed_modules(head, tree)
    print(f"HEAD {head}, staged tree {tree}", flush=True)
    env = os.environ.copy()
    if env.get("BALD_LEAN_MODULES"):
        env["BALD_LEAN_MODULES"] = str(Path(env["BALD_LEAN_MODULES"]).resolve())
    env.pop("BALD_LEAN_OBJECTS", None)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        names = snapshot(tree, work)
        if not changed <= names or names & {"Init", "Lean", "Std"}:
            raise ValueError("missing staged source or shadowed library")
        out = work / "out"
        out.mkdir()
        env["LEAN_PATH"] = str(out)
        (work / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
        subprocess.run([ROOT / "scripts/check-lean-version.sh"], cwd=work, env=env, check=True)
        with chdir(work):
            prefix = subprocess.check_output(["lean", "--print-prefix"], text=True, env=env).strip()
            prerequisites, fresh = plan(changed, imports(names, env), Path(prefix) / "lib/lean")
        print("Changed:", *sorted(changed), flush=True)

        def compile_group(label, modules):
            print(f"{label} ({len(modules)}):", *sorted(modules), flush=True)
            if modules:
                subprocess.run([sys.executable, COMPILER, *sorted(modules)], cwd=work, env=env, check=True)

        compile_group("Prerequisites", prerequisites)
        env.pop("BALD_LEAN_MODULES", None)
        compile_group("Fresh", fresh)
        if candidate() != (head, tree):
            raise ValueError("HEAD or staged inputs changed during verification")
    print(f"Incremental Lean check passed for {tree}. Separate gates and replays still apply.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    try:
        check()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Incremental check failed: {error}. Resolve inputs or run the full relevant checks.")
