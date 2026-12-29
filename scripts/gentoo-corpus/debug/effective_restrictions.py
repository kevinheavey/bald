#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Compare recorded Gentoo debug terms offline. See effective-restrictions.md."""

import argparse
from collections import defaultdict
from io import BytesIO
import json
import os
from pathlib import Path
import sys
import tarfile

from base_evidence import members, verify
from retry_plan import DIGESTS, PILOT, REVISION, SOURCES, TREE
from review_notices import CPV, decode, sha, unique

MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
FIELDS = ("LICENSE", "USE", "RESTRICT")


def exact(cpv):
    if not isinstance(cpv, str) or not CPV.fullmatch(cpv):
        raise ValueError(f"expected exact category/package-version, got {cpv!r}")
    return cpv


def index(rows):
    if not isinstance(rows, list):
        raise ValueError("expected an array of packages")
    return unique((exact(row["cpv"]), (i, row)) for i, row in enumerate(rows))


class Evidence:
    def __init__(self):
        self.files = {}
        self.pins = {}
        self.installed = set()
        self.packages = defaultdict(list)
        self.issues = []

    def read(self, root, name, label, expected=None):
        path = root.resolve(strict=True) / name
        if path.resolve(strict=True) != path or not path.is_file():
            raise ValueError(f"expected regular file without symlinks: {label}")
        data = path.read_bytes()
        digest = sha(data)
        if expected is not None and digest != expected:
            raise ValueError(f"SHA-256 mismatch: {label}")
        self.files[label] = digest
        return data

    def rows(self, root, name, label, expected, columns):
        # Parse exactly the bytes we hashed. Never give Arrow a URI or directory.
        import pyarrow.parquet as pq

        data = self.read(root, name, label, expected)
        return pq.ParquetFile(BytesIO(data)).read(columns=["cpv", *columns]).to_pylist()

    def issue(self, cpv, kind, **details):
        self.issues.append(dict(cpv=cpv, kind=kind, **details))

    def observe(self, cpv, source, flags, *, target=None, fields=FIELDS, lower=False):
        if not isinstance(flags, dict):
            raise ValueError(f"{source}: expected a flags object")
        values, missing, empty = {}, [], []
        for field in fields:
            key = field.lower() if lower else field
            if key not in flags:
                missing.append(field)
                values[field] = None
                self.issue(cpv, "missing", field=field, source=source)
                continue
            value = flags[key]
            if not isinstance(value, str) or "\0" in value:
                raise ValueError(f"{source}: invalid {key}")
            values[field] = value
            if value == "":
                empty.append(field)
            if not value.strip() and (field == "LICENSE" or value != ""):
                self.issue(cpv, "blank", field=field, source=source)
        row = dict(source=source, values=values, missing=missing, empty=empty)
        if target is not None:
            row["capture"] = target
        self.packages[cpv].append(row)
        return row

    def capture(self, root, target, owners, all_installed):
        directory = target.replace("/", "__")

        def load(name):
            path = f"{directory}/{name}"
            label = f"captures/{path}"
            return label, decode(self.read(root, path, label))

        installed, snapshot = load("records/installed.json")
        if not isinstance(snapshot, dict) or snapshot.get("target") != target:
            raise ValueError(f"{installed}: target mismatch for {target}")
        if not isinstance(snapshot.get("input_owners"), dict):
            raise ValueError(f"{installed}: expected an input_owners mapping")
        packages = index(snapshot.get("packages"))
        effective, flags = load("effective.json")
        category, pf = target.split("/")
        identity = {"cpv": target, "target": target, "CPV": target, "CATEGORY": category, "PF": pf}
        if any(flags[k] != v for k, v in identity.items() if k in flags):
            raise ValueError(f"{effective}: target mismatch for {target}")
        self.observe(target, effective, flags, target=target)

        # collect.py reports installed owners by path. Do not guess generated
        # files' owners or interpret paths in the reviewer's filesystem.
        recorded = {exact(c) for c in snapshot["input_owners"].values()}
        selected = owners | recorded
        if all_installed:
            selected.update(packages)
        if target in packages:
            selected.add(target)  # This may be an earlier install. Keep both.
        self.installed.update(selected)
        for cpv in sorted(selected):
            if cpv not in packages:
                self.issue(cpv, "absent package", source=installed, capture=target)
                continue
            i, package = packages[cpv]
            row = self.observe(cpv, f"{installed}#/packages/{i}", package, target=target)
            row["in_input_owners"] = cpv in recorded

    def reviewed_recipes(self, spec, wanted, *, installed=False):
        expected, filename = spec
        path = Path(filename)
        label = "review/base-recipes.json" if installed else "review/recipes.json"
        key = "flags" if installed else "effective"
        data = self.read(path.parent, path.name, label, expected)
        rows = index(decode(data))
        for cpv in sorted(wanted):
            if cpv not in rows:
                self.issue(cpv, "absent package", source=label)
                continue
            i, row = rows[cpv]
            self.observe(cpv, f"{label}#/{i}/{key}", row[key])

    def pilot(self, root):
        manifest = self.read(root, "SHA256SUMS", "pilot/SHA256SUMS", MANIFEST)
        hashes = unique(line.split("  ", 1)[::-1] for line in manifest.decode().splitlines())

        def load(name):
            return decode(self.read(root, name, "pilot/" + name, hashes[name]))

        pins = load("provenance.json")
        if pins["sources"] != SOURCES or pins["tree"] != TREE:
            raise ValueError("wrong pilot sources or Gentoo tree")
        self.pins.update(
            corpus=REVISION,
            pilot=PILOT,
            sources=SOURCES,
            tree=TREE,
            base_tar_sha256=pins["base_tar_sha256"],
            bald=pins["bald"],
            collect_sha256=pins["bald_scripts"]["collect.py"],
        )
        targets = index(load("recipes.json"))
        base = index(load("base-recipes.json"))
        if targets.keys() & base.keys():
            raise ValueError("overlapping pilot targets and installed packages")
        if not self.packages:
            self.installed.update(base)
        wanted = set(self.packages) or targets.keys() | base.keys()
        for cpv in sorted(wanted):
            if cpv in targets:
                i, row = targets[cpv]
                self.observe(cpv, f"pilot/recipes.json#/{i}/effective", row["effective"])
            elif cpv in base:
                i, row = base[cpv]
                self.observe(cpv, f"pilot/base-recipes.json#/{i}/flags", row["flags"])
            else:
                self.issue(cpv, "absent package", source="pilot")
        for name, expected, fields in (
            ("packages.parquet", targets.keys(), FIELDS),
            ("licenses.parquet", targets.keys() | base.keys(), ("LICENSE",)),
            ("sources.parquet", targets.keys() | base.keys(), ("LICENSE",)),
        ):
            label = "pilot/" + name
            rows = self.rows(root, name, label, hashes[name], [k.lower() for k in fields])
            if {r["cpv"] for r in rows} != expected:
                raise ValueError(f"{label}: inconsistent CPV coverage")
            for i, row in enumerate(rows):
                if row["cpv"] in wanted:
                    self.observe(row["cpv"], f"{label}#row={i}", row, fields=fields, lower=True)

    def base(self, path):
        # Only compare packages actually selected as installed. A compile
        # target is not necessarily installed, even after a successful build.
        if not path.is_file() or path.is_symlink():
            raise ValueError("expected a regular base.tar")
        verify(path, DIGESTS["base.tar"])
        self.files["base.tar"] = DIGESTS["base.tar"]
        self.pins.update(corpus=REVISION, base_tar_sha256=DIGESTS["base.tar"])
        names = {f"var/db/pkg/{c}/{f}" for c in self.installed for f in FIELDS}
        contents = members(path, names)
        for cpv in sorted(self.installed):
            prefix = f"var/db/pkg/{cpv}/"
            # Mirror collect.py's file reads. An absent member has no value.
            flags = {
                field: contents[prefix + field].decode().strip()
                for field in FIELDS
                if prefix + field in contents
            }
            if flags:
                self.observe(cpv, "base.tar#" + prefix, flags)
            else:
                self.issue(cpv, "absent package", source="base.tar")

    def release(self, path):
        name = "packages.parquet"
        label = "release/" + name
        self.pins.update(corpus=REVISION, tree=TREE)
        columns = ["license", "use", "restrict", "tree_commit"]
        rows = index(self.rows(path.parent, path.name, label, DIGESTS[name], columns))
        for cpv in sorted(self.packages):
            if cpv not in rows:
                self.issue(cpv, "absent package", source=label)
                continue
            i, row = rows[cpv]
            if row["tree_commit"] != TREE:
                raise ValueError(f"{label}: wrong Gentoo tree for {cpv}")
            observed = self.observe(cpv, f"{label}#row={i}", row, lower=True)
            # build-dataset.py uses .get(field, "") for every one of these.
            if observed["empty"]:
                observed["possibly_defaulted"] = observed["empty"]

    def sources(self, root):
        self.pins.update(sources=SOURCES)
        name = "sources.parquet"
        label = "sources/" + name
        rows = self.rows(root, name, label, DIGESTS[name], ["license"])
        seen = set()
        for i, row in enumerate(rows):
            cpv = row["cpv"]
            if cpv in self.packages:
                seen.add(cpv)
                self.observe(cpv, f"{label}#row={i}", row, fields=("LICENSE",), lower=True)
        for cpv in sorted(self.packages.keys() - seen):
            self.issue(cpv, "absent package", source=label)

        # Configurations describe alternatives for source selection, not
        # additional observations of one build's effective USE.
        name = "configurations.parquet"
        label = "sources/" + name
        rows = self.rows(root, name, label, DIGESTS[name], ["use"])
        choices = defaultdict(list)
        for i, row in enumerate(rows):
            if row["cpv"] in self.packages:
                choices[row["cpv"]].append(dict(source=f"{label}#row={i}", USE=row["use"]))
        for cpv, observations in sorted(self.packages.items()):
            alternatives = {frozenset(c["USE"].split()) for c in choices[cpv]}
            if not alternatives:
                self.issue(cpv, "absent package", source=label)
                continue
            for row in observations:
                use = row["values"].get("USE")
                if use is not None and frozenset(use.split()) not in alternatives:
                    self.issue(cpv, "no matching USE configuration", source=row["source"])
        return choices

    def report(self, configurations):
        for cpv, observations in sorted(self.packages.items()):
            for field in FIELDS:
                values = {row["values"].get(field) for row in observations} - {None}
                if len(values) > 1:
                    self.issue(cpv, "mismatch", field=field)
        return dict(
            pins=self.pins,
            sha256=self.files,
            packages=self.packages,
            configurations=configurations,
            issues=self.issues,
        )


def main(argv=None):
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Exit 1 reports gaps or differences. No result grants approval.",
    )
    parser.add_argument("--captures", type=Path, help="private root with category__PF directories")
    parser.add_argument(
        "--cpv", action="append", default=[], help="exact capture target (repeatable)"
    )
    parser.add_argument(
        "--owner",
        action="append",
        default=[],
        help="extra installed CPV in each capture (repeatable)",
    )
    parser.add_argument(
        "--all-installed", action="store_true", help="include the entire VDB inventory"
    )
    parser.add_argument(
        "--recipes",
        nargs=2,
        metavar=("SHA256", "PATH"),
        help="compare captured targets to pinned recipes.json",
    )
    parser.add_argument(
        "--base-recipes",
        nargs=2,
        metavar=("SHA256", "PATH"),
        help="compare installed CPVs to pinned base-recipes.json",
    )
    parser.add_argument("--public-part", type=Path, help="local pinned public pilot metadata")
    parser.add_argument(
        "--base-tar", type=Path, help="pinned uncompressed base.tar for installed CPVs"
    )
    parser.add_argument("--release-packages", type=Path, help="pinned root packages.parquet")
    parser.add_argument("--sources", type=Path, help="directory with both pinned source indexes")
    parser.add_argument("--out", type=Path, help="new private JSON file (default stdout)")
    args = parser.parse_args(argv)
    if not args.captures and not args.public_part:
        parser.error("supply --captures or --public-part")
    private = args.cpv or args.owner or args.all_installed or args.recipes or args.base_recipes
    if (args.captures and not args.cpv) or (private and not args.captures):
        parser.error("use --captures with at least one --cpv for capture options")

    try:
        evidence = Evidence()
        targets = unique((exact(c).replace("/", "__"), c) for c in args.cpv)
        owners = {exact(c) for c in args.owner}
        if len(owners) != len(args.owner):
            raise ValueError("duplicate --owner")
        for cpv in sorted(targets.values()):
            evidence.capture(args.captures, cpv, owners, args.all_installed)
        if args.recipes:
            evidence.reviewed_recipes(args.recipes, args.cpv)
        if args.base_recipes:
            evidence.reviewed_recipes(args.base_recipes, evidence.installed, installed=True)
        if args.public_part:
            evidence.pilot(args.public_part)
        if args.base_tar:
            evidence.base(args.base_tar)
        if args.release_packages:
            evidence.release(args.release_packages)
        configurations = evidence.sources(args.sources) if args.sources else {}
        report = evidence.report(configurations)
        data = json.dumps(report, sort_keys=True, indent=2) + "\n"
        if args.out:
            with open(
                args.out,
                "x",
                encoding="utf-8",
                opener=lambda path, flags: os.open(path, flags, 0o600),
            ) as out:
                out.write(data)
        else:
            sys.stdout.write(data)
        return int(bool(report["issues"]))
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        ImportError,
        tarfile.TarError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
