#!/usr/bin/env python3
"""Check that the mutants of the Lean catalogs compile, without proving anything.

    scripts/check-mutants.py [REV]
    scripts/check-mutants.py --all --format pe

CI makes these edits (scripts/crates-aeneas*-mutations.tsv) only after a push. One that does not
compile stops its job there. By default this takes the mutants that are new or changed since REV,
and those that edit a file that changed since. REV is where this branch left origin/main.

Each edited crate becomes a package of its own in one workspace, so Cargo compiles them all at
once and what they share only once. It keeps that in target/mutants.
"""

import argparse
import csv
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
HOME = ROOT / "target/mutants"


def load_runner():
    spec = importlib.util.spec_from_file_location("check_crates_aeneas", ROOT / "scripts/check-crates-aeneas.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


runner = load_runner()


def edited_file(row):
    return f"crates/{runner.source_crate(row)}/{row['file'].rpartition(':')[2]}"


def edit(row):
    """What decides whether a mutant compiles, apart from the code around it."""
    return edited_file(row), row["before"], row["after"]


def affected(rows, old, touched):
    """The `rows` whose edit is not in `old`, or whose file is in `touched`."""
    known = {edit(row) for row in old}
    return [row for row in rows if edit(row) not in known or edited_file(row) in touched]


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def rows_at(rev, path):
    if not git("ls-tree", rev, "--", path):
        return []
    text = git("show", f"{rev}:{path}")
    return list(csv.DictReader(text.splitlines(), delimiter="\t", quoting=csv.QUOTE_NONE))


def package(crates, name, row):
    """Write the edited crate as the package `name`."""
    source, target = runner.source_crate(row), crates / name
    shutil.copytree(ROOT / "crates" / source, target)
    path = target / row["file"].rpartition(":")[2]
    path.write_text(path.read_text().replace(row["before"], row["after"]))
    manifest = target / "Cargo.toml"
    text, count = re.subn(rf'^name = "{re.escape(source)}"$', f'name = "{name}"', runner.without_lints(manifest.read_text()), count=1, flags=re.M)
    if count != 1:
        raise ValueError(f"expected the name of {source} in its manifest")
    if not re.search(r"^\[lib\]$", text, re.M):
        # The code may name its own crate.
        text += f'\n[lib]\nname = "{source.replace("-", "_")}"\n'
    manifest.write_text(text)


def check(rows):
    """Compile the edited crates. Return the errors of each that does not compile."""
    tree = HOME / "tree"
    shutil.rmtree(tree, ignore_errors=True)
    (tree / "crates").mkdir(parents=True)
    for entry in ROOT.iterdir():
        if entry.name not in {"crates", "target", ".git", "Cargo.toml"}:
            (shutil.copy if entry.name == "Cargo.lock" else os.symlink)(entry, tree / entry.name)
    for entry in (ROOT / "crates").iterdir():
        (tree / "crates" / entry.name).symlink_to(entry)
    names = {f"mutant-{i}": row for i, row in enumerate(rows)}
    for name, row in names.items():
        package(tree / "crates", name, row)
    members = ", ".join(f'"crates/{name}"' for name in names)
    manifest, count = re.subn(r"^members = .*$", f"members = [{members}]", (ROOT / "Cargo.toml").read_text(), flags=re.M)
    if count != 1:
        raise ValueError("expected one line with the members of the workspace")
    (tree / "Cargo.toml").write_text(manifest)
    done = subprocess.run(
        ["cargo", "check", "--quiet", "--keep-going", "--lib", "--no-default-features", "--message-format=json",
         *(part for name in names for part in ("-p", name))],
        cwd=tree, env={**os.environ, "CARGO_TARGET_DIR": str(HOME / "cargo"), "CARGO_INCREMENTAL": "0", "CARGO_PROFILE_DEV_DEBUG": "0"},
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    failed = {}
    for line in done.stdout.splitlines():
        message = json.loads(line)
        if message.get("reason") != "compiler-message" or message["message"]["level"] != "error":
            continue
        name = Path(message["manifest_path"]).parent.name
        if name in names:
            failed.setdefault(name, []).append(message["message"]["rendered"])
    if done.returncode and not failed:
        raise ValueError(f"cargo check failed\n{done.stderr}")
    return [(names[name], "".join(errors)) for name, errors in failed.items()]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("rev", nargs="?")
    parser.add_argument("--all", action="store_true", help="check every mutant")
    parser.add_argument("--format", action="append", choices=["shared", *runner.FORMATS], help="only the catalog of this format; repeatable")
    args = parser.parse_args()
    rev = None if args.all else args.rev or git("merge-base", "HEAD", "origin/main").strip()
    touched = set() if args.all else set(git("diff", "--name-only", rev).splitlines())
    # Entries, also of several catalogs, can share an edit.
    users, read = {}, {}
    for form in args.format or ["shared", *runner.FORMATS]:
        stem = "" if form == "shared" else form
        found = runner.catalog(stem or None, read)[1]
        if not args.all:
            found = affected(found, rows_at(rev, f"scripts/crates-aeneas{stem and '-' + stem}-mutations.tsv"), touched)
        for row in found:
            users.setdefault(edit(row), []).append((form, row))
    failed = check([shared[0][1] for shared in users.values()]) if users else []
    entries = {}
    for row, errors in failed:
        for form, user in users[edit(row)]:
            print(f"{user['case']} of the {form} entry {user['crate']} does not compile:", file=sys.stderr)
            entries.setdefault(form, set()).add(user["crate"])
        print(errors, file=sys.stderr)
    if failed:
        print("Change `after` in the rows of these mutants in scripts/crates-aeneas*-mutations.tsv, so that the edit compiles and still\n"
              "breaks the theorem. `mutant` is what the case gives after the edit. Then run this script again, and check that the\n"
              "proofs reject the mutants:", file=sys.stderr)
        for form, names in entries.items():
            print(f"  scripts/check-crates-aeneas.py --format {form} ~/aeneas {' '.join(sorted(names))}", file=sys.stderr)
    print(f"mutants: {len(users) - len(failed)} of {len(users)} compile")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
