#!/usr/bin/env python3
"""Run standalone proofs on a pin and compare the pass with a staged combination.

From each repository root, using the same stable environment and helper pair:

  env -i PATH="$PATH" python3 scripts/verify-proof-batch.py run "$(git rev-parse HEAD)" /tmp/pass.json CliDriverReplay
  env -i PATH="$PATH" python3 scripts/verify-proof-batch.py compare /tmp/pass.json CliDriverReplay

Choose a new file in a trusted directory outside Git for each run. A failed
run never replaces an earlier result. Compare exits 0 for matching inputs,
1 for changes and 2 for errors. As with proof-inputs.py, trust the evidence,
tools and stable checkout during each operation. Only the specified proof
batch is covered. See Rollup verification in scripts/README.md for the remaining checks.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


INPUTS = Path(__file__).resolve().with_name("proof-inputs.py")
PASS = "compile-lean.py --deps passed"


def evidence_path(path):
    parent = path.parent.resolve(strict=True)
    if any((directory / ".git").exists() for directory in (parent, *parent.parents)):
        raise ValueError("keep evidence outside Git worktrees")
    if subprocess.run(["git", "rev-parse", "--git-dir"], cwd=parent,
                      capture_output=True).returncode == 0:
        raise ValueError("keep evidence outside Git directories")
    return parent / path.name


def record(args):
    return subprocess.check_output(
        [sys.executable, INPUTS, "record", "--", args.commit, *args.modules])


def run(args, path, scratch):
    if path.exists() or path.is_symlink():
        raise ValueError("use a new evidence path")
    before = record(args)
    build = scratch / "modules"
    if os.pathsep in str(build):
        raise ValueError("invalid Lean search path")
    build.mkdir()
    subprocess.run([sys.executable, "../scripts/compile-lean.py", "--deps", "--", *args.modules],
                   cwd="verification", env=dict(os.environ, LEAN_PATH=str(build)), check=True)
    # Re-record to check HEAD and the whole staged tree, even for unrelated edits.
    if record(args) != before:
        raise ValueError("pinned checkout or proof inputs changed during compilation")
    evidence = json.loads(before)
    for source in evidence["inputs"]["files"]:
        if source.endswith(".lean") and not (build / Path(source).with_suffix(".olean").name).is_file():
            raise ValueError(f"missing compiled module for {source}")
    result = scratch / "pass.json"
    result.write_text(json.dumps({PASS: evidence}, indent=2, sort_keys=True) + "\n")
    # Same filesystem, atomic publication without overwriting a concurrent pass.
    os.link(result, path)
    print("Passed", args.commit, "tree", evidence["tree"], *args.modules)
    return 0


def compare(args, path, scratch):
    result = json.loads(path.read_bytes())
    if not isinstance(result, dict) or set(result) != {PASS}:
        raise ValueError("expected a passing batch result")
    snapshot = scratch / "inputs.json"
    snapshot.write_text(json.dumps(result[PASS]))
    status = subprocess.run(
        [sys.executable, INPUTS, "compare", "--", snapshot, *args.modules]).returncode
    return status if status in (0, 1) else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    actions = parser.add_subparsers(required=True)
    for action in (run, compare):
        command = actions.add_parser(action.__name__)
        command.set_defaults(action=action)
        if action is run:
            command.add_argument("commit")
        command.add_argument("evidence", type=Path)
        command.add_argument("modules", nargs="+")
    args = parser.parse_args()
    path = evidence_path(args.evidence)
    with tempfile.TemporaryDirectory(dir=path.parent) as directory:
        return args.action(args, path, Path(directory))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.CalledProcessError, RecursionError) as error:
        print("verify-proof-batch:", error, file=sys.stderr)
        sys.exit(2)
