#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard"]
# ///
"""Bind private wave32part10 candidates to pinned notice evidence, offline."""

import argparse
import csv
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from check_capture import classify, regular
import review_notices as notices
import review_owners as owners
from review_owners import parse, require, sha

# extract10.py at 85cda5fb458c9155da6d265ad44a17b27cc0eb26, test_release.
EXTRACTION = "458cd62687214ee86ba91802da77da1922f176bbd3ee7bf20cc917fd35de8470"
FIELDS = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(path, targets):
    selected, cases, digests = {}, set(), set()
    skipped = 0
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        require(next(reader, None) == FIELDS, "unexpected candidates header")
        for fields in reader:
            require(len(fields) == len(FIELDS), f"invalid CSV row {reader.line_num}")
            cpv, cid, digest, name, output = fields
            require(notices.CPV.fullmatch(cpv), f"invalid CPV on row {reader.line_num}")
            if cpv not in targets:
                skipped += 1
                continue
            require(re.fullmatch("[0-9a-f]{24}", cid) and owners.SHA.fullmatch(digest),
                    f"{cpv}: invalid case or capture digest")
            require(re.fullmatch(r"[\w.+-]+\.json", name, re.ASCII) and output,
                    f"{cpv}: expected record basename and output")
            records = selected.setdefault(cpv, {})
            require(name not in records and cid not in cases and digest not in digests,
                    f"{cpv}: duplicate selection on row {reader.line_num}")
            cases.add(cid)
            digests.add(digest)
            records[name] = dict(zip(FIELDS, fields, strict=True))
    require(selected, "no wave32part10 candidates")
    return selected, skipped


def metadata(root, cpv, package):
    require(package["cp"] == owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected unapproved ownership draft")

    def read(name, key):
        data = regular(root, name).read_bytes()
        require(sha(data) == package[key], f"{cpv}: stale {name}")
        return parse(data)

    effective = read("effective.json", "effective_sha256")
    if (root / "status").exists():
        require(regular(root, "status").read_text().strip() == "0", f"{cpv}: build failed")
    if (root / "archives").exists():
        lines = regular(root, "archives").read_text().splitlines()
        require({tuple(line.split()) for line in lines} == {tuple(effective["A"].split())},
                f"{cpv}: conflicting compile A")

    inst = read("records/installed.json", "installed_sha256")
    require(inst["target"] == cpv, f"{cpv}: installed target mismatch")
    require(isinstance(inst["input_owners"], dict), f"{cpv}: invalid installed owners")
    inventory = owners.unique((p["cpv"], owners.terms(p)) for p in inst["packages"])
    target = owners.terms(effective)
    require(isinstance(target["restrict"], str), f"{cpv}: missing effective RESTRICT")
    if cpv in inventory:
        installed = inventory[cpv]
        require(installed["license"] == target["license"]
                and installed["restrict"] in (None, target["restrict"]),
                f"{cpv}: installed and effective terms disagree")
    inventory[cpv] = target
    shipped = {e["output_build_id"] for e in inst.get("target_elf", [])
               if e.get("output_build_id")}
    return effective, inventory, inst["input_owners"], shipped


def verify_record(links, row, package, inventory, installed, shipped):
    cpv, name, digest = row["cpv"], row["record"], row["capture_sha256"]
    label = f"{cpv} {name}"
    raw = regular(links, name).read_bytes()
    require(sha(raw) == digest, f"{label}: capture SHA-256 mismatch")
    record = parse(raw)
    require(classify(record, cpv) is None and record.get("cp", package["cp"]) == package["cp"],
            f"{label}: not a matching complete GNU link")
    require(isinstance(record["argv0"], str) and record["argv0"]
            and isinstance(record["args"], list) and record["args"]
            and type(record["output_size"]) is int, f"{label}: invalid invocation")
    case = owners.candidate(record, cpv, installed, inventory, shipped)
    require(case["case_id"] == row["case_id"] == record.get("case_id", case["case_id"])
            and case["output"] == row["output"], f"{label}: case or output mismatch")
    require(package["candidates"].get(digest) == dict(case, record=name),
            f"{label}: stale candidate or ownership evidence")
    sizes = {}
    for item in record["inputs"] + record.get("response_files", []):
        require(type(item["size"]) is int
                and sizes.setdefault(item["sha256"], item["size"]) == item["size"],
                f"{label}: inconsistent input size")
        owner = case["input_owners"][item["path"]]
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {item['path']!r}")
    return case["input_owners"]


def observation(draft, cpv, owner, info):
    entry = draft["owners"][owner]
    require(notices.CPV.fullmatch(owner)
            and re.fullmatch(r"[A-Za-z0-9+_.?!()| -]+", info["license"])
            and entry["license"] == info["license"]
            and entry["observations"][cpv] == info,
            f"{cpv}: inconsistent LICENSE or RESTRICT for {owner}")
    require(entry["notices"] == [] and "missing_restrict" not in entry
            and all(entry[key] is False for key in (
                "redistributable", "notices_reviewed", "restrictions_reviewed"
            )), f"{owner}: expected unreviewed owner")
    require(info["restrict"] is None or isinstance(info["restrict"], str),
            f"{owner}: invalid RESTRICT")
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['restrict']}")
    flags = {"LICENSE": info["license"]}
    if info["restrict"] is not None:
        flags["RESTRICT"] = info["restrict"]
    return flags


def verify(captures, draft, selected):
    packages, effective, base, inventory = {}, {}, {}, {}
    for cpv, records in sorted(selected.items()):
        package = draft["packages"][cpv]
        root = captures / cpv.replace("/", "__")
        flags, terms, installed, shipped = metadata(root, cpv, package)
        effective[cpv], inventory[cpv] = flags, terms
        links = root / "records/links-bfd"
        # review_notices reads every sibling when looking up raw digests.
        for path in links.glob("*.json"):
            regular(links, path.name)
        approved = {}
        used = {cpv}
        for row in records.values():
            mapping = verify_record(links, row, package, terms, installed, shipped)
            used.update(mapping.values())
            # Wire key required by review_notices.coverage. No role or attestation.
            approved[row["capture_sha256"]] = {"input_owners": mapping}
        packages[cpv] = {"approved": approved}
        for owner in sorted(used):
            observed = observation(draft, cpv, owner, terms[owner])
            if owner != cpv:
                require(owner not in selected, f"{cpv}: cross-target owner {owner}")
                require(base.setdefault(owner, observed) == observed,
                        f"{owner}: inconsistent installed terms across captures")

    # A global snapshot also covers unselected packages' private inventories.
    if "snapshot" in draft and selected.keys() == draft["packages"].keys():
        unsigned = draft.copy()
        digest = unsigned.pop("snapshot")
        require(sha(json.dumps([unsigned, inventory], sort_keys=True).encode()) == digest,
                "stale ownership snapshot")
    issues = []
    uses = notices.coverage(captures, packages, set(selected), set(base), issues)
    require(not issues, f"coverage mismatch: {issues}")
    return packages, effective, base, uses


def bind(captures, draft, candidates, work, out):
    work = work.resolve(strict=True)
    raw = regular(work, "evidence.json").read_bytes()
    require(sha(raw) == EXTRACTION, "expected pinned extract10.py evidence.json")
    source = parse(raw)
    selected, skipped = selection(candidates, source["owners"])
    captures = captures.resolve(strict=True)
    draft_bytes = draft.read_bytes()
    draft = parse(draft_bytes)
    packages, effective, base, uses = verify(captures, draft, selected)
    evidence = {
        "review_required": True,
        "source_revision": source["source_revision"],
        "public_revision": source["public_revision"],
        "part": source["part"],
        "extractor_evidence_sha256": EXTRACTION,
        "ownership_draft_sha256": sha(draft_bytes),
        "packages": packages,
        "owners": {},
    }
    gaps = {
        "review_required": True,
        "skipped_other_rows": skipped,
        "targets": {},
        "shared_owners": {},
    }
    for cpv, flags in effective.items():
        owner = source["owners"][cpv]
        archive = source["archives"][cpv]
        require(flags["LICENSE"].strip() == owner["license"], f"{cpv}: LICENSE mismatch")
        require(isinstance(flags.get("A"), str)
                and flags["A"].split() == [Path(archive["path"]).name],
                f"{cpv}: archive mismatch")
        for item in owner["upstream"] + list(owner["texts"].values()):
            regular(work / "sources", item["path"])
            notices.checked(work / "sources", item["path"], item["sha256"])
        evidence["owners"][cpv] = dict(owner, restrict=flags["RESTRICT"], redistributable=False)
        package = draft["packages"][cpv]
        gaps["targets"][cpv] = {
            "effective_sha256": package["effective_sha256"],
            "installed_sha256": package["installed_sha256"],
            "records": selected[cpv],
            "archive": {k: archive[k] for k in ("path", "size", "sha256", "ebuild_sha256", "patches")},
            "source_gaps": archive["gaps"],
            "exceptions": owner["exceptions"],
        }
    for cpv, flags in base.items():
        info = {"license": flags["LICENSE"], "redistributable": False}
        missing = ["upstream attribution", "license texts"]
        if "RESTRICT" in flags:
            info["restrict"] = flags["RESTRICT"]
        else:
            missing.append("installed RESTRICT")
        evidence["owners"][cpv] = info
        hints = []
        for target, digest, group, name in uses[cpv]:
            case = draft["packages"][target]["candidates"][digest]
            if "possible_generators" in case["evidence"][name]:
                hints.append([target, digest, group, name])
        gaps["shared_owners"][cpv] = {
            "missing": missing, "uses": uses[cpv], "generator_hints": hints,
        }

    files = {
        "evidence.json": evidence,
        "gaps.json": gaps,
        "recipes.json": [{"cpv": cpv, "effective": flags} for cpv, flags in effective.items()],
        "base-recipes.json": [{"cpv": cpv, "flags": flags} for cpv, flags in sorted(base.items())],
    }
    out.mkdir(mode=0o700)
    for name, data in files.items():
        path = out / name
        path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        path.chmod(0o600)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    try:
        bind(**vars(args))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, csv.Error) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
