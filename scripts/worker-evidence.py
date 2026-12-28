#!/usr/bin/env python3
"""Write a staged worker report or collect commit claims for publisher review.

Exit 0 on structurally complete intake, 1 for any issues. Never run reported
commands or decide whether coverage is sufficient.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

CHECK = Path(__file__).resolve().with_name("check-integration-tree.sh")
REQUIRED = ("Validated-main", "Validated-checks", "Validated-inputs", "Validation-gaps")


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], text=True,
                                   stderr=subprocess.PIPE).rstrip("\n")


def resolve(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}")


def issues(fields, commit, tree):
    if not fields:
        return ["missing evidence"]
    problems = []
    for name in REQUIRED:
        if name not in fields:
            problems.append(f"missing {name}")
    for name, values in fields.items():
        if any(not value.strip() for value in values):
            problems.append(f"empty {name}")
        if name in ("Validated-main", "Tested-tree") and len(values) != 1:
            problems.append(f"duplicate {name}")
    if "Tested-tree" in fields and fields["Tested-tree"] != [tree]:
        problems.append("Tested-tree differs from resolved tree")
    for base in fields.get("Validated-main", []):
        if not re.fullmatch(f"[0-9a-f]{{{len(commit)}}}", base):
            problems.append("Validated-main requires a full commit ID")
            continue
        # An ancestor is its own merge base. Comparing IDs also rejects tag objects.
        try:
            ancestor = git("merge-base", base, commit)
        except subprocess.CalledProcessError:
            ancestor = None
        if ancestor != base:
            problems.append("Validated-main is not a known ancestor")
    return problems


def parse_fields(body):
    """Older topic reports can include whole command blocks under one label."""
    fields = {}
    current = None
    for line in body.splitlines():
        name, sep, value = line.partition(":")
        if sep and name in (*REQUIRED, "Tested-tree"):
            current = name
            fields.setdefault(name, []).append(value.strip())
        elif not line.strip():
            current = None
        elif current in ("Validated-checks", "Validated-inputs", "Validation-gaps"):
            fields[current][-1] += "\n" + line
    return fields


def read(ref):
    report = {"ref": ref}
    try:
        commit = resolve(ref)
        output = git("show", "-s", "--no-notes", "--no-show-signature", "--format=%T%n%b", commit)
        tree, _, body = output.partition("\n")
        fields = parse_fields(body)
        report.update(commit=commit, tree=tree, fields=fields)
        report["issues"] = issues(fields, commit, tree)
    except (subprocess.CalledProcessError, UnicodeError) as error:
        report["issues"] = [str(error)]
    return report


def metadata(value):
    if not value.strip() or not value.isprintable():
        raise argparse.ArgumentTypeError("expected one nonempty printable line")
    return value.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(required=True, dest="command")
    body = commands.add_parser("body", help="print a commit body for the clean staged candidate")
    body.add_argument("--main", required=True, help="pinned main commit")
    body.add_argument("--tested-tree", help="require this exact pre-check tree ID")
    for flag in ("checks", "inputs", "gaps"):
        body.add_argument("--" + flag, required=True, type=metadata)
    intake = commands.add_parser("read", help="print a JSON array in ref order")
    intake.add_argument("refs", nargs="+")
    args = parser.parse_args()
    if args.command == "read":
        reports = [read(ref) for ref in args.refs]
        print(json.dumps(reports, indent=2))
        return int(any(report["issues"] for report in reports))

    try:
        candidate = subprocess.check_output([CHECK], text=True).strip()
        tree = candidate.removeprefix("Candidate tree ")
        if not re.fullmatch("[0-9a-f]{40}|[0-9a-f]{64}", tree):
            parser.error("unexpected candidate tree output")
        fields = {
            "Validated-main": [resolve(args.main)],
            "Validated-checks": [args.checks],
            "Validated-inputs": [args.inputs],
            "Validation-gaps": [args.gaps],
            "Tested-tree": [tree if args.tested_tree is None else args.tested_tree],
        }
        problems = issues(fields, resolve("HEAD"), tree)
    except subprocess.CalledProcessError as error:
        parser.error(str(error))
    if problems:
        parser.error(", ".join(problems))
    for name, (value,) in fields.items():
        print(f"{name}: {value}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
