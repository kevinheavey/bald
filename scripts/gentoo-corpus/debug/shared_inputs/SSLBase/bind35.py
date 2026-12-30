#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind pinned SSLBase notices to selected private GNU link inputs offline."""

import argparse
import hashlib
import json
import os
import re
import sys
from itertools import groupby
from pathlib import Path

import zstandard

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
import review_notices as notices
import review_owners as review
from base_evidence import require, sha
from retry_plan import DIGESTS
from validate import decode_member

from ssl_base import CPV

# Both files are deterministic outputs of ssl_base.stage. Pin the evidence
# independently of its own recipe and notice hashes, including paths and gaps.
EVIDENCE = "41feb6f988c64070df6b7585b30d52258e5ee1325bfe659c08760bb611b66255"
RECIPES = "0876f7d412a49695b22ed94787a043cf5ef5a6f6cdb8c9f44a4afdf7fe49cd72"
# Additional collect.py fields from the same base.tar VDB.
BUILD = {
    "BUILD_ID": "1",
    "BUILD_TIME": "1792949257",
    "SLOT": "0/3",
    "CHOST": "x86_64-pc-linux-gnu",
    "repository": "gentoo",
    "EAPI": "8",
    "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs",
}
GCC = "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64"


def regular(path):
    require(path.resolve(strict=True) == path and path.is_file(), f"unsafe file {path}")
    return path


def stage(root):
    root = root.resolve(strict=True)

    def read(name, digest):
        regular(root / name)
        return notices.checked(root, name, digest)

    evidence = notices.decode(read("base-evidence.json", EVIDENCE))
    (recipe,) = notices.decode(read("base-recipes.json", RECIPES))
    owner = evidence["owners"][CPV]
    require(
        evidence["base_recipes_sha256"] == RECIPES
        and recipe["cpv"] == CPV
        and owner["license"] == recipe["flags"]["LICENSE"]
        and evidence["review_required"] is True,
        "inconsistent SSLBase stage",
    )
    for item in [*owner["texts"].values(), *owner["upstream"]]:
        read(item["path"], item["sha256"])
    return recipe, evidence


def check_draft(captures, raw, release_objects):
    """Recreate the unedited review_owners.py draft, including its snapshot."""
    draft = review.parse(raw)
    targets = draft["packages"]
    require(
        isinstance(targets, dict)
        and targets
        and CPV not in targets
        and all(notices.CPV.fullmatch(t) for t in targets),
        "expected exact consumer CPVs",
    )
    directories = review.unique((t.replace("/", "__"), t) for t in targets)
    for name in directories:
        root = captures / name
        regular(root / "effective.json")
        regular(root / "records/installed.json")
        folder = root / "records/links-bfd"
        require(folder.resolve(strict=True) == folder, "unsafe record directory")
        for path in folder.glob("*.json"):
            regular(path)

    fresh, inventory = review.scan(captures, targets)
    wanted = {
        digest
        for package in fresh["packages"].values()
        for case in package["candidates"].values()
        for digest in case["inputs"].values()
    }
    with release_objects.open("rb") as index:
        require(
            hashlib.file_digest(index, "sha256").hexdigest()
            == DIGESTS["objects.parquet"],
            "wrong release objects.parquet SHA-256",
        )
        index.seek(0)
        fresh["release_matches"] = review.release_matches(index, wanted)

    def encode(value):
        return json.dumps(value, sort_keys=True, allow_nan=False).encode()

    fresh["snapshot"] = sha(encode([fresh, inventory]))
    require(encode(draft) == encode(fresh), "stale or edited ownership draft")
    return fresh


def installed_path(path):
    # These directory walks were checked in the pinned base. Do not normalize
    # arbitrary '..' components across possible symlinks or consult the host.
    directory, _, leaf = re.sub("/+", "/", path).rpartition("/")
    if directory in ("/usr/lib64", GCC, "/lib64"):
        return "/usr/lib64/" + leaf
    return None


def check_input(item, group, owner, claims, paths):
    path = item["path"]
    name = installed_path(path)
    require(
        group == "inputs" and item.get("response_file", False) is False, "response file"
    )
    require("real_path" not in item, "expected raw capture path fields")
    require(name in paths, "unsupported installed path")
    reference = paths[name]
    real = reference["resolved"]
    require(
        owner == CPV
        and ("owner" not in item or item["owner"] == CPV)
        and all(claims.get(p) == CPV for p in (path, name, real)),
        "missing or conflicting installed owner",
    )
    links = []
    if re.sub("/+", "/", path).startswith("/lib64/"):
        links.append({"link": "/lib64", "target": "usr/lib64"})
    if name != real:
        links.append({"link": name, "target": real.rsplit("/", 1)[1]})
    require(item.get("real", path) == real, "wrong or missing real path")
    require(item.get("symlinks", []) == links, "wrong or missing symlink chain")
    require(
        "error" not in item
        and type(item["size"]) is int
        and item["size"] == reference["size"]
        and item["sha256"] == reference["sha256"],
        "wrong input size or SHA-256",
    )
    return {
        "owner": CPV,
        "path": path,
        "installed_path": name,
        "resolved": real,
        "symlinks": links,
        "size": item["size"],
        "sha256": item["sha256"],
    }


def check_object(store, item):
    digest = item["sha256"]
    path = regular(store / digest[:2] / (digest + ".zst"))
    require(path.stat().st_size <= 16 << 20, "oversized stored object")
    blob = path.read_bytes()
    data = decode_member(blob, item["size"])
    require(len(data) == item["size"] and sha(data) == digest, "wrong stored object")
    return sha(blob)


def capture_file(path, expected):
    data = regular(path).read_bytes()
    require(sha(data) == expected, "capture changed during review")
    return review.parse(data)


def selected(draft, captures, selection):
    """Use original record hashes, even when two links have the same case ID."""
    require(selection, "select at least one raw capture")
    require(len({d for _, d in selection}) == len(selection), "repeated selection")
    for target, entries in groupby(sorted(selection), key=lambda pair: pair[0]):
        require(target in draft["packages"], "unknown target")
        package = draft["packages"][target]
        root = captures / target.replace("/", "__")
        records = root / "records"
        status = root / "status"
        if status.exists() or status.is_symlink():
            require(regular(status).read_bytes().strip() == b"0", "failed target build")
        installed = capture_file(
            records / "installed.json", package["installed_sha256"]
        )
        effective = capture_file(root / "effective.json", package["effective_sha256"])
        category, pf = target.split("/")
        identity = {
            "cpv": target,
            "CPV": target,
            "target": target,
            "CATEGORY": category,
            "PF": pf,
        }
        for _, digest in entries:
            require(
                digest in package["candidates"], "unknown or excluded capture SHA-256"
            )
            candidate = package["candidates"][digest]
            rec = capture_file(records / "links-bfd" / candidate["record"], digest)
            for row in (effective, rec, rec.get("env", {})):
                require(
                    isinstance(row, dict)
                    and all(row[k] == v for k, v in identity.items() if k in row),
                    "capture target mismatch",
                )
            require(
                type(rec["exit"]) is int and type(rec["output_size"]) is int,
                "invalid link result",
            )
            yield (
                root,
                installed,
                rec,
                candidate,
                {
                    "target": target,
                    "capture_sha256": digest,
                    "case_id": candidate["case_id"],
                    "installed_sha256": package["installed_sha256"],
                    "effective_sha256": package["effective_sha256"],
                    "matches": [],
                },
            )


def observations(record, candidate, paths):
    """Include competing claims, including unresolved inputs and response files."""
    hashes = {entry["sha256"] for entry in paths.values()}
    for group in ("inputs", "response_files"):
        for index, item in enumerate(record.get(group, [])):
            path = item["path"]
            owner = candidate["input_owners"][path]
            if (
                owner == CPV
                or CPV in candidate["evidence"][path].values()
                or item.get("owner") == CPV
                or installed_path(path) in paths
                or item.get("real") in paths
                or item.get("real_path") in paths
                or item["sha256"] in hashes
            ):
                yield group, index, item, owner


def bind(stage_dir, draft_path, captures, selection, release_objects, store=None):
    recipe, evidence = stage(stage_dir)
    paths = evidence["installed_paths"][CPV]
    build = {
        **recipe["flags"],
        **BUILD,
        "RESTRICT": evidence["owners"][CPV]["restrict"],
    }
    raw = draft_path.read_bytes()
    captures = captures.resolve(strict=True)
    draft = check_draft(captures, raw, release_objects)
    cases, issues, checked = [], [], {}
    for root, installed, record, candidate, case in selected(
        draft, captures, selection
    ):
        cases.append(case)
        claims = installed["input_owners"]
        label = f"{case['target']} {case['capture_sha256']}"
        inputs = list(observations(record, candidate, paths))
        if not inputs:
            continue
        provider = next((p for p in installed["packages"] if p["cpv"] == CPV), None)
        if not provider:
            issues.append(f"{label}: missing installed owner {CPV}")
            continue
        differences = [k for k in build if provider.get(k) != build[k]]
        for key in ("location", "ebuild_sha256", "build_environment_sha256"):
            if key in provider and provider[key] != recipe[key]:
                differences.append(key)
        if differences:
            issues.append(
                f"{label}: missing or different installed {', '.join(differences)}"
            )
            continue
        location = store.resolve(strict=True) if store else root / "store"
        for group, index, item, owner in inputs:
            try:
                match = check_input(item, group, owner, claims, paths)
                key = location, item["sha256"]
                if key not in checked:
                    checked[key] = check_object(location, item)
                case["matches"].append(
                    dict(match, group=group, index=index, stored_sha256=checked[key])
                )
            except (ValueError, OSError, zstandard.ZstdError) as exc:
                issues.append(f"{label} {group}[{index}] {item['path']!r}: {exc}")

    if not issues and not any(c["matches"] for c in cases):
        issues.append(f"no selected installed input for {CPV}")
    return {
        "review_required": True,
        "owners": {} if issues else evidence["owners"],
        "issues": issues,
        "gaps": [
            *evidence["gaps"],
            (
                "Check capture authenticity, ownership and build history independently. "
                "collect.py omits private ebuild and build environment hashes."
            ),
            (
                "Only the listed OpenSSL inputs were compared. Review all other inputs, "
                "consumer terms, notices, host data and replay separately."
            ),
        ],
        "draft_sha256": sha(raw),
        "snapshot": draft["snapshot"],
        "selected": cases,
        "reference": {
            "revision": evidence["revision"],
            "part": evidence["part"],
            "manifest_sha256": evidence["manifest_sha256"],
            "base_tar_sha256": evidence["base_tar_sha256"],
            "sources": evidence["sources"],
            "source_index_sha256": evidence["source_index_sha256"],
            "tree": evidence["tree"],
            "base_evidence_sha256": EVIDENCE,
            "base_recipes_sha256": RECIPES,
            "release_objects_sha256": DIGESTS["objects.parquet"],
            "recipe": recipe,
            "installed": build,
        },
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True, help="ssl_base.py output")
    parser.add_argument(
        "--draft", type=Path, required=True, help="unedited ownership draft"
    )
    parser.add_argument("--captures", type=Path, required=True)
    parser.add_argument("--release-objects", type=Path, required=True)
    parser.add_argument(
        "--store", type=Path, help="shared store instead of per-target store"
    )
    parser.add_argument(
        "--select",
        action="append",
        nargs=2,
        required=True,
        metavar=("TARGET", "CAPTURE_SHA256"),
    )
    parser.add_argument("--out", type=Path, required=True, help="new private JSON file")
    args = parser.parse_args(argv)
    try:
        report = bind(
            args.stage,
            args.draft,
            args.captures,
            args.select,
            args.release_objects,
            args.store,
        )
        with open(
            args.out,
            "x",
            encoding="utf-8",
            opener=lambda path, flags: os.open(path, flags, 0o600),
        ) as output:
            json.dump(report, output, indent=2, sort_keys=True)
            output.write("\n")
        return int(bool(report["issues"]))
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
