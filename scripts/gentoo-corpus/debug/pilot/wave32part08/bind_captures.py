# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind selected wave32part08 captures to private notice drafts. See binding.md."""

import argparse
import csv
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import check_capture
import review_notices
import review_owners
from review_owners import parse, require, sha

# Gentoo32Attribution08 at 8268f91cb3daf9f226828bf7c2458ec989df0855.
TARGETS_SHA = "00d2aa488b191a6ba39db3e4b55dbbb42bf232e0884b5d3725832e9055c99b06"
OWNERS_SHA = "b41d20436dc95fef3b65de84783d72969dc20ac98c616dd42d63554a6b0d90f1"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def pinned(path, expected):
    data = path.read_bytes()
    require(sha(data) == expected, f"untrusted {path.name}")
    return parse(data)


def selection(path, targets):
    """A CSV can span many parts. Only open captures belonging to this part."""
    selected, digests, cases = {}, set(), set()
    with path.open(encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream, strict=True)
        require(next(rows, None) == HEADER, "unexpected candidates header")
        for values in rows:
            require(len(values) == len(HEADER), f"wrong field count on line {rows.line_num}")
            row = dict(zip(HEADER, values, strict=True))
            cpv = row["cpv"]
            require(review_notices.CPV.fullmatch(cpv), f"invalid CPV on line {rows.line_num}")
            if cpv not in targets:
                continue
            digest, case, name = row["capture_sha256"], row["case_id"], row["record"]
            require(review_owners.SHA.fullmatch(digest), f"{cpv}: invalid capture digest")
            require(Path(name).name == name and name.endswith(".json") and name.isprintable(),
                    f"{cpv}: unsafe record name")
            require(digest not in digests and case not in cases, f"{cpv}: duplicate selection")
            digests.add(digest)
            cases.add(case)
            selected.setdefault(cpv, {})[digest] = row
    require(selected, "no wave32part08 candidates")
    return selected


def metadata(root, cpv, package, target):
    def read(name, digest):
        data = check_capture.regular(root, name).read_bytes()
        require(sha(data) == digest, f"{cpv}: stale {name}")
        return parse(data)

    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unapproved ownership draft")
    status = root / "status"
    if status.exists() or status.is_symlink():
        require(check_capture.regular(root, "status").read_text().strip() == "0",
                f"{cpv}: failed build")
    effective = read("effective.json", package["effective_sha256"])
    installed = read("records/installed.json", package["installed_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    require(effective["LICENSE"].strip() == target["license"], f"{cpv}: effective LICENSE")
    require(isinstance(effective.get("RESTRICT"), str), f"{cpv}: missing effective RESTRICT")
    if "A" in effective:
        require(effective["A"].split() == [Path(target["archive"]).name],
                f"{cpv}: captured archive differs from source pin")

    inventory = review_owners.unique(
        (row["cpv"], review_owners.terms(row)) for row in installed["packages"]
    )
    # Compile-only jobs need not install the target. Check any corroborating
    # VDB fields before review_owners' effective terms replace this entry.
    terms = review_owners.terms(effective)
    if cpv in inventory:
        entry = inventory[cpv]
        require(entry["license"] == terms["license"]
                and entry["restrict"] in (None, terms["restrict"]),
                f"{cpv}: conflicting installed LICENSE or RESTRICT")
    inventory[cpv] = terms
    return effective, installed, inventory


def link(folder, row, draft_case, installed, inventory):
    cpv, name, digest = row["cpv"], row["record"], row["capture_sha256"]
    raw = check_capture.regular(folder, name).read_bytes()
    require(sha(raw) == digest, f"{cpv}: raw SHA-256 mismatch for {name}")
    record = parse(raw)
    reason = check_capture.classify(record, cpv)
    require(reason is None, f"{cpv}: {name}: {reason}")
    require("cp" not in record or record["cp"] == review_owners.cp(cpv),
            f"{cpv}: package mismatch for {name}")
    require(isinstance(record["argv0"], str) and record["argv0"]
            and isinstance(record["args"], list) and type(record["output_size"]) is int,
            f"{cpv}: invalid link identity for {name}")
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    case = review_owners.candidate(record, cpv, installed["input_owners"], inventory, shipped)
    case_id = case["case_id"]
    require(case_id == row["case_id"] == record.get("case_id", case_id)
            and case["output"] == row["output"], f"{cpv}: case or output mismatch for {name}")
    require(draft_case == dict(case, record=name), f"{cpv}: stale candidate or owners for {name}")
    mapping = case["input_owners"]
    for item in record["inputs"] + record.get("response_files", []):
        path = item["path"]
        owner = mapping[path]
        require(owner is not None, f"{cpv}: unresolved owner for {path!r} in {name}")
        require(type(item["size"]) is int and item.get("owner", owner) == owner,
                f"{cpv}: invalid size or owner for {path!r} in {name}")
    return mapping


def selected_links(root, rows, package, installed, inventory):
    folder = root / "records/links-bfd"
    # review_notices hashes all JSON files here, including unselected probes.
    for path in folder.glob("*.json"):
        check_capture.regular(folder, path.name)
    bindings, used, generators = {}, {installed["target"]}, {}
    for digest, row in sorted(rows.items()):
        require(digest in package["candidates"], f"missing candidate {digest}")
        case = package["candidates"][digest]
        mapping = link(folder, row, case, installed, inventory)
        bindings[digest] = {"input_owners": mapping}
        used.update(mapping.values())
        for path, proof in case["evidence"].items():
            if "possible_generators" in proof:
                generators[path] = proof["possible_generators"]
    return bindings, used, generators


def check_owner(draft, cpv, owner, terms):
    row = draft["owners"][owner]
    require(owner == cpv or owner not in draft["packages"], f"{cpv}: cross-target owner {owner}")
    require(row["observations"][cpv] == terms and row["license"] == terms["license"]
            and terms["license"], f"{cpv}: inconsistent terms for {owner}")
    restriction = terms["restrict"]
    require(not terms["blocked"] and (restriction is None or isinstance(restriction, str)),
            f"{cpv}: blocked or invalid RESTRICT for {owner}")
    require(row["notices"] == [] and all(row[key] is False for key in (
        "redistributable", "notices_reviewed", "restrictions_reviewed"
    )), f"{owner}: expected unreviewed owner")


def shared_recipes(shared, owners):
    base = []
    for owner, observations in sorted(shared.items()):
        # Never extend one capture's known RESTRICT to another missing it.
        restrictions = {info["restrict"] for info in observations.values()}
        require(len(restrictions - {None}) <= 1, f"{owner}: conflicting RESTRICT")
        expression = next(iter(observations.values()))["license"]
        flags = {"LICENSE": expression}
        info = {"license": expression, "redistributable": False}
        if None not in restrictions:
            flags["RESTRICT"] = info["restrict"] = restrictions.pop()
        base.append({"cpv": owner, "flags": flags})
        owners[owner] = info
    return base


def bind(args, out):
    targets = pinned(HERE / "targets.json", TARGETS_SHA)
    selected = selection(args.candidates, targets)
    draft = parse(args.draft.read_bytes())
    sources = pinned(args.work / "owners.json", OWNERS_SHA)["owners"]
    members = parse((args.work / "members.json").read_bytes())
    captures = args.captures.resolve(strict=True)
    packages, owners, recipes = {}, {}, []
    shared, gaps, inventories = {}, {}, {}
    for cpv, rows in sorted(selected.items()):
        target = targets[cpv]
        require(sha(json.dumps(members[cpv], sort_keys=True).encode()) == target["members_sha256"],
                f"{cpv}: member inventory mismatch")
        package = draft["packages"][cpv]
        root = captures / cpv.replace("/", "__")
        flags, installed, inventory = metadata(root, cpv, package, target)
        inventories[cpv] = inventory
        fields = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
        recipes.append({"cpv": cpv, "effective": fields})
        bindings, used, generators = selected_links(root, rows, package, installed, inventory)
        # This key selects records in review_notices. No role or attestation.
        packages[cpv] = {"approved": bindings}
        for owner in sorted(used):
            terms = inventory[owner]
            check_owner(draft, cpv, owner, terms)
            if owner != cpv:
                shared.setdefault(owner, {})[cpv] = terms
        owners[cpv] = dict(sources[cpv], restrict=flags["RESTRICT"], redistributable=False)
        gaps[cpv] = {
            "records": [rows[d] for d in sorted(rows)],
            "effective_sha256": package["effective_sha256"],
            "installed_sha256": package["installed_sha256"],
            "archive": target["archive"],
            "archive_sha256": target["sha256"],
            "members_sha256": target["members_sha256"],
            "capture_A_missing": "A" not in flags,
            "possible_generators": generators,
            "exceptions": target["exceptions"],
            "build_helpers": [path for path, item in members[cpv].items()
                              if item.get("scope") == "build helper" and item["parts"]],
            "member_gaps": {path: item["gap"] for path, item in members[cpv].items()
                            if "gap" in item},
        }

    snapshot = draft.pop("snapshot")
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    # Mixed drafts can include packages outside the available snapshot.
    complete = draft["packages"].keys() == inventories.keys()
    if complete:
        require(sha(json.dumps([draft, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")

    base = shared_recipes(shared, owners)

    def save(name, data):
        path = out / name
        path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return path

    evidence = {"packages": packages, "owners": owners, "review_required": True}
    review = review_notices.review(argparse.Namespace(
        recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
        evidence=save("evidence.json", evidence), captures=captures,
        sources=args.work / "sources", public_part=None, out=out / "notice-stage",
    ))
    issues = {owner: [] for owner in shared}
    for issue in review["issues"]:
        owner, _, detail = issue.partition(": ")
        require(owner in shared, issue)
        issues[owner].append(detail)
    save("notice-draft.json", review)
    save("gaps.json", {
        "review_required": True,
        "snapshot": snapshot,
        "snapshot_checked": complete,
        "targets": gaps,
        "shared_owners": {
            owner: {
                "observations": observations,
                "issues": issues[owner],
                "missing_restrict": sorted(c for c, t in observations.items()
                                           if t["restrict"] is None),
                "uncovered": review["uncovered"][owner],
            }
            for owner, observations in shared.items()
        },
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        require(not args.out.exists() and not args.out.is_symlink(), "destination exists")
        with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
            bind(args, Path(tmp))
            Path(tmp).rename(args.out)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, csv.Error) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
