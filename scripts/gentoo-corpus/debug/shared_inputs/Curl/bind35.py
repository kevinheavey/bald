"""Join pinned Curl notice evidence to selected, unedited ownership candidates offline."""

import argparse
import io
import json
import os
import sys
from itertools import groupby
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices
import review_owners
from base_evidence import require, sha
from retry_plan import DIGESTS, PILOT, REVISION
from shared_inputs.Curl import extract
from validate import decode_member

CPV = extract.CPV
OBJECTS = DIGESTS["objects.parquet"]
# Byte pins from the unmodified extract.py output, including all notice hashes.
OUTPUTS = {
    "base-recipes.json": "a93e69d7a8fd15cd5c384ebd698b5d48ea6b49edbf7c337077a61f3340011f89",
    "evidence.json": "38ed163b17d6db355750d3f90ec04aa17f25bfdc7708b4dbc7c0b7b051d4dbb7",
    "ownership.json": "e4e9c2977a0552837eab3bdc380d52924b404222994d6c79c51a6e6b543f6c26",
}
# Canonical collect.py packages entry from the pinned base VDB (see binding35.md).
INSTALLED = "004dcb520b3d559dd95e67089d1b587b09008c51262121aa9afe394eab056c61"


def public(stage):
    """Authenticate the entire mapping and recipe before using any of their paths."""
    files = {
        name: review_notices.decode(review_notices.checked(stage, name, digest))
        for name, digest in OUTPUTS.items()
    }
    mapping = files["ownership.json"]
    (recipe,) = files["base-recipes.json"]
    owner = files["evidence.json"]["owners"][CPV]
    require(
        recipe["cpv"] == mapping["owner"] == CPV
        and mapping["object"]["shared"] is True
        and mapping["object"]["sha256"] == extract.DIGEST
        and recipe["flags"]["LICENSE"] == owner["license"]
        and recipe["flags"]["RESTRICT"] == owner["restrict"],
        "inconsistent Curl evidence",
    )
    for item in [*owner["texts"].values(), *owner["upstream"]]:
        review_notices.checked(stage, "sources/" + item["path"], item["sha256"])
    return mapping, recipe, owner


def regular(path):
    require(path.resolve(strict=True) == path and path.is_file(), "expected regular file")
    return path


def verified_json(path, digest):
    data = regular(path).read_bytes()
    require(sha(data) == digest, f"stale {path.name}")
    return review_owners.parse(data)


def snapshot(captures, draft, objects):
    """Reproduce review_owners.py, including excluded records and the inventory."""
    targets = draft["packages"]
    require(
        isinstance(targets, dict)
        and targets
        and all(review_notices.CPV.fullmatch(t) for t in targets),
        "expected exact target CPVs",
    )
    review_owners.unique((t.replace("/", "__"), t) for t in targets)
    for target in targets:
        directory = captures / target.replace("/", "__")
        regular(directory / "effective.json")
        regular(directory / "records/installed.json")
        links = directory / "records/links-bfd"
        require(links.resolve(strict=True) == links and links.is_dir(), "invalid links directory")
        for path in links.glob("*.json"):
            regular(path)

    fresh, inventory = review_owners.scan(captures, targets)
    wanted = {
        digest
        for package in fresh["packages"].values()
        for case in package["candidates"].values()
        for digest in case["inputs"].values()
    }
    data = objects.read_bytes()
    require(sha(data) == OBJECTS, "wrong release objects.parquet")
    fresh["release_matches"] = review_owners.release_matches(io.BytesIO(data), wanted)
    fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
    require(
        json.dumps(fresh, sort_keys=True) == json.dumps(draft, sort_keys=True),
        "stale or edited review_owners draft",
    )
    return fresh


def build_issues(installed, recipe):
    rows = [row for row in installed["packages"] if row["cpv"] == CPV]
    if len(rows) != 1:
        return ["missing exact installed Curl CPV"]
    (row,) = rows
    issues = [
        f"missing or changed installed {key}"
        for key, value in recipe["flags"].items()
        if row.get(key) != value
    ]
    # This additionally covers BUILD_ID, BUILD_TIME, SLOT, CHOST and the rest
    # of the collector's fields, even when two builds have identical flags.
    if sha(json.dumps(row, sort_keys=True).encode()) != INSTALLED:
        issues.append("installed build differs from pinned base VDB")
    return issues


def input_issues(item, group, owner, claims, mapping):
    """Compare capture spellings verbatim, never resolve a guest path on this host."""
    path = item["path"]
    link = extract.LIB + ".4" if path == extract.LIB + ".4" else extract.LIB
    real = mapping["real_path"]
    obj = mapping["object"]
    issues = []
    if group != "inputs" or item.get("response_file", False) is not False:
        issues.append("unexpected Curl response file")
    if path not in mapping["paths"]:
        issues.append("unlisted raw path")
    if owner != CPV or item.get("owner", CPV) != CPV:
        issues.append("missing or conflicting candidate owner")
    if any(claims.get(name) != CPV for name in (path, link, real)):
        issues.append("missing or conflicting installed owner")
    if item.get("real") != real or item.get("real_path", real) != real:
        issues.append("wrong real path")
    if item.get("symlinks") != [{"link": link, "target": Path(real).name}]:
        issues.append("wrong symlink chain")
    if "error" in item or item["sha256"] != obj["sha256"]:
        issues.append("wrong or incomplete Curl digest")
    if type(item["size"]) is not int or item["size"] != obj["size"]:
        issues.append("wrong Curl size")
    return issues


def verify_store(store, obj):
    digest = obj["sha256"]
    path = store / digest[:2] / (digest + ".zst")
    data = decode_member(regular(path).read_bytes(), obj["size"])
    require(len(data) == obj["size"] and sha(data) == digest, "bad stored libcurl")


def check_target(target, info):
    category, pf = target.split("/")
    identity = {"target": target, "cpv": target, "CPV": target, "CATEGORY": category, "PF": pf}
    require(
        isinstance(info, dict) and all(info.get(k, v) == v for k, v in identity.items()),
        "capture target mismatch",
    )


def selected_record(directory, target, digest, package, claims, mapping, build_errors):
    require(review_owners.SHA.fullmatch(digest), "expected raw capture SHA-256")
    require(digest in package["candidates"], "selection is not a candidate for target")
    case = package["candidates"][digest]
    record = verified_json(directory / "records/links-bfd" / case["record"], digest)
    check_target(target, record)
    check_target(target, record.get("env", {}))
    require(
        type(record["exit"]) is int and type(record["output_size"]) is int,
        "invalid capture output",
    )
    result = {
        "target": target,
        "capture_sha256": digest,
        "case_id": case["case_id"],
        "installed_sha256": package["installed_sha256"],
        "effective_sha256": package["effective_sha256"],
        "bindings": [],
        "other_inputs": {},
        "issues": [],
    }
    seen = set()
    for group in ("inputs", "response_files"):
        result["other_inputs"][group] = 0
        for index, item in enumerate(record.get(group, [])):
            path = item["path"]
            owner = case["input_owners"][path]
            if not (
                path in mapping["paths"]
                or item.get("real") == mapping["real_path"]
                or item["sha256"] == extract.DIGEST
                or CPV in (owner, item.get("owner"))
            ):
                result["other_inputs"][group] += 1
                continue
            reasons = input_issues(item, group, owner, claims, mapping)
            if path in seen:
                reasons.append("repeated Curl path")
            seen.add(path)
            details = dict(group=group, index=index, path=path, sha256=item["sha256"])
            if reasons:
                result["issues"].append(dict(details, reasons=reasons))
            else:
                result["bindings"].append(
                    dict(
                        details,
                        owner=CPV,
                        size=item["size"],
                        real=item["real"],
                        symlinks=item["symlinks"],
                    )
                )
    if seen and build_errors:
        result["issues"].append({"reasons": build_errors})
        result["bindings"].clear()
    return result


def bind(args):
    mapping, recipe, owner = public(args.curl)
    captures = args.captures.resolve(strict=True)
    data = args.draft.read_bytes()
    draft = snapshot(captures, review_owners.parse(data), args.release_objects)
    selected = sorted(tuple(pair) for pair in args.select)
    require(selected and len(set(selected)) == len(selected), "empty or duplicate selection")
    gaps = [
        "Verify capture provenance, build completion, roles and all other owners separately.",
        "The source index lacks this CPV. Check the fallback tree, patches, signature and rebuild.",
        "The extracted curl.se source URL needs separate source review before packing.",
        "Review linked files, generated code, attribution, exceptions and redistribution rights.",
    ]
    records = []
    stores = set()
    for target, choices in groupby(selected, key=lambda choice: choice[0]):
        require(target in draft["packages"] and target != CPV, "expected a consumer target")
        directory = captures / target.replace("/", "__")
        package = draft["packages"][target]
        installed = verified_json(directory / "records/installed.json", package["installed_sha256"])
        build_errors = build_issues(installed, recipe)
        check_target(
            target, verified_json(directory / "effective.json", package["effective_sha256"])
        )
        status = directory / "status"
        build_status = None
        if status.exists() or status.is_symlink():
            require(regular(status).read_bytes().strip() == b"0", "unsuccessful target build")
            build_status = 0
        store = args.store or directory / "store"
        for _, digest in choices:
            record = selected_record(
                directory, target, digest, package, installed["input_owners"], mapping, build_errors
            )
            record["build_status"] = build_status
            records.append(record)
            if record["bindings"]:
                record["store_verified"] = args.store is not None or store.exists()
                if record["store_verified"]:
                    stores.add(store.resolve(strict=True))
    for store in sorted(stores):
        verify_store(store, mapping["object"])
    if any(row.get("store_verified") is False for row in records):
        gaps.append(
            "No local store for some bindings. Only their recorded size and digest were checked."
        )
    matched = any(row["bindings"] for row in records)
    if not matched:
        gaps.append("No selected inputs match the pinned shared libcurl.")
    # A single owner row must never silently cover another build in the selection.
    if any(row["issues"] for row in records):
        gaps.append("Withheld the Curl owner for the entire selection. See the record issues.")
        matched = False
    return {
        "review_required": True,
        "redistributable": False,
        "packages": {},
        "owners": {CPV: owner} if matched else {},
        "draft_sha256": sha(data),
        "snapshot": draft["snapshot"],
        "pins": {
            "cpv": CPV,
            "object": mapping["object"],
            "corpus_revision": REVISION,
            "pilot": PILOT,
            "pilot_manifest_sha256": extract.PILOT,
            "base_tar_sha256": DIGESTS["base.tar"],
            "sources_revision": extract.SOURCES,
            "release_objects_sha256": OBJECTS,
            "matching_tree": extract.TREE,
            "outputs": OUTPUTS,
            "installed_row_sha256": INSTALLED,
            "flags": recipe["flags"],
            "ebuild_sha256": recipe["ebuild_sha256"],
            "build_environment_sha256": recipe["build_environment_sha256"],
        },
        "records": records,
        "gaps": gaps,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--curl", type=Path, required=True, help="unchanged extract.py output directory"
    )
    parser.add_argument("--draft", type=Path, required=True, help="unedited review_owners.py JSON")
    parser.add_argument(
        "--captures", type=Path, required=True, help="same private snapshot as the draft"
    )
    parser.add_argument(
        "--release-objects", type=Path, required=True, help="pinned root objects.parquet"
    )
    parser.add_argument("--out", type=Path, required=True, help="new private JSON file")
    parser.add_argument("--store", type=Path, help="verify libcurl in a shared object store")
    parser.add_argument(
        "--select",
        nargs=2,
        metavar=("TARGET", "RAW_SHA256"),
        action="append",
        required=True,
        help="exact consumer CPV and SHA-256 of a raw candidate, repeatable",
    )
    args = parser.parse_args(argv)
    try:
        result = bind(args)
        with open(
            args.out,
            "x",
            encoding="utf-8",
            opener=lambda path, flags: os.open(path, flags, 0o600),
        ) as out:
            json.dump(result, out, indent=2, sort_keys=True)
            out.write("\n")
        return int(not result["owners"])
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
