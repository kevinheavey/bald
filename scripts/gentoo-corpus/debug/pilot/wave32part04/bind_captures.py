"""Bind selected Wave 32 part 04 links to private notice evidence, offline."""

import argparse
import csv
import io
import json
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices
import review_owners
from check_capture import classify, regular
from review_owners import parse, require, sha, terms, unique

# extract04.py at 39bc8c62d59e463a571896bc39238b4e40d08525. Covers the
# CPVs, archive inventories, source and pilot revisions and every excerpt pin.
EVIDENCE_SHA256 = "639c1e0e982fb33daba0e7645ce1512d8df9e4b33d45c556685c4ce9629ec346"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    ignored = 0
    for row in rows:
        require(len(row) == len(HEADER), f"invalid CSV row {rows.line_num}")
        cpv, case_id, digest, name, output = row
        require(review_notices.CPV.fullmatch(cpv), f"invalid CPV {cpv!r}")
        if cpv not in targets:
            ignored += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", case_id) and review_owners.SHA.fullmatch(digest),
            f"{cpv}: invalid case ID or capture digest",
        )
        require(
            re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII) and output,
            f"{cpv}: invalid record name or empty output",
        )
        cases = selected.setdefault(cpv, {})
        require(
            case_id not in ids and digest not in hashes and name not in cases,
            f"{cpv}: duplicate selection {name}",
        )
        ids.add(case_id)
        hashes.add(digest)
        cases[name] = (case_id, digest, output)
    require(selected, "no wave32part04 records selected")
    return selected, ignored


def metadata(root, cpv, package, archive):
    require(
        package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected an unreviewed ownership draft",
    )
    if (root / "status").exists() or (root / "status").is_symlink():
        require(regular(root, "status").read_text().strip() == "0", f"{cpv}: failed build")

    def read(name, field):
        raw = regular(root, name).read_bytes()
        require(sha(raw) == package[field], f"{cpv}: stale {name}")
        return parse(raw)

    installed = read("records/installed.json", "installed_sha256")
    flags = read("effective.json", "effective_sha256")
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    require(
        isinstance(installed["packages"], list) and isinstance(installed["input_owners"], dict),
        f"{cpv}: invalid installed package or owner inventory",
    )
    require(isinstance(flags.get("RESTRICT"), str), f"{cpv}: missing effective RESTRICT")
    if "A" in flags:
        require(
            flags["A"].split() == [Path(archive["path"]).name],
            f"{cpv}: captured A differs from pinned archive",
        )

    inventory = unique((p["cpv"], terms(p)) for p in installed["packages"])
    effective = terms(flags)
    if cpv in inventory:
        for field in ("license", "restrict"):
            value = inventory[cpv][field]
            require(
                value is None or value == effective[field],
                f"{cpv}: installed and effective {field} differ",
            )
    inventory[cpv] = effective
    # Only pass captured fields needed for notice and source review.
    fields = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    require(all(isinstance(v, str) for v in fields.values()), f"{cpv}: invalid effective flags")
    return installed, fields, inventory


def records(root, cpv, package, selected, installed, inventory):
    links = root / "records/links-bfd"
    # review_notices.coverage hashes all JSON files here to detect duplicate records.
    for path in links.glob("*.json"):
        regular(links, path.name)
    shipped = {
        e["output_build_id"] for e in installed.get("target_elf", []) if e.get("output_build_id")
    }
    bound, used, sizes = {}, {cpv}, {}
    for name, (case_id, digest, output) in sorted(selected.items()):
        label = f"{cpv} {name}"
        raw = regular(links, name).read_bytes()
        require(sha(raw) == digest, f"{label}: raw capture hash mismatch")
        record = parse(raw)
        require(classify(record, cpv) is None, f"{label}: ineligible link")
        require(
            record.get("cp", package["cp"]) == package["cp"]
            and isinstance(record["argv0"], str)
            and record["argv0"]
            and isinstance(record["args"], list)
            and type(record["output_size"]) is int,
            f"{label}: invalid link metadata",
        )
        # The pinned ld-capture.py records each direct @file before invoking ld.
        # A new ownership draft alone cannot detect an omitted response file.
        responses = record.get("response_files", [])
        expected = [a[1:] for a in record["args"] if a.startswith("@") and len(a) > 1]
        require(
            [item["path"] for item in responses] == expected,
            f"{label}: response files differ from arguments",
        )
        case = review_owners.candidate(record, cpv, installed["input_owners"], inventory, shipped)
        case["record"] = name
        require(
            case["case_id"] == case_id == record.get("case_id", case_id)
            and case["output"] == output,
            f"{label}: case ID or output mismatch",
        )
        require(
            name not in package["excluded"] and case == package["candidates"].get(digest),
            f"{label}: stale draft candidate or ownership",
        )
        owners = case["input_owners"]
        for item in record["inputs"] + responses:
            owner = owners[item["path"]]
            size = item["size"]
            require(
                type(size) is int and sizes.setdefault(item["sha256"], size) == size,
                f"{label}: invalid or inconsistent input size",
            )
            require(
                isinstance(owner, str) and owner in inventory and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {item['path']!r}",
            )
            used.add(owner)
        require(
            any(owners[item["path"]] == cpv for item in record["inputs"]),
            f"{label}: no target-owned input",
        )
        # 'approved' is the review_notices selector. Never assign a packer role.
        bound[digest] = {
            k: case[k]
            for k in (
                "record",
                "case_id",
                "output",
                "inputs",
                "input_owners",
                "evidence",
                "owners_reviewed",
            )
        }
    return bound, used


def owner_flags(draft, target, owner, observation):
    require(
        review_notices.CPV.fullmatch(owner) and (owner == target or owner not in draft["packages"]),
        f"{target}: invalid or cross-target owner {owner}",
    )
    require(owner in draft["owners"], f"{target}: missing draft owner {owner}")
    row = draft["owners"][owner]
    require(
        row["observations"][target] == observation
        and row["license"] == observation["license"]
        and re.fullmatch(r"[A-Za-z0-9+_.?!()| -]+", row["license"]),
        f"{target}: inconsistent LICENSE or RESTRICT evidence for {owner}",
    )
    require(
        row["redistributable"] is False
        and row["notices"] == []
        and row["restrictions_reviewed"] is False
        and row["notices_reviewed"] is False
        and "missing_restrict" not in row,
        f"{owner}: expected unreviewed evidence",
    )
    require(not observation["blocked"], f"{owner}: blocked RESTRICT {observation['blocked']}")
    flags = {"LICENSE": row["license"]}
    if observation["restrict"] is not None:
        require(isinstance(observation["restrict"], str), f"{owner}: invalid RESTRICT")
        flags["RESTRICT"] = observation["restrict"]
    return flags


def check_snapshot(draft, inventories):
    # review_owners hashes the whole batch, including inventories for unrelated
    # targets. A subset can only verify its own records and observations.
    if "snapshot" not in draft:
        require("release_matches" not in draft, "missing draft snapshot")
        return False
    require(review_owners.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    if draft["packages"].keys() != inventories.keys():
        return False
    body = {k: v for k, v in draft.items() if k != "snapshot"}
    digest = sha(json.dumps([body, inventories], sort_keys=True).encode())
    require(digest == draft["snapshot"], "stale draft snapshot")
    return True


def target_sources(work, info, files):
    for item in [*info["upstream"], *info["texts"].values()]:
        name = item["path"]
        regular(work / "sources", name)
        files["sources/" + name] = review_notices.checked(work / "sources", name, item["sha256"])


def bind(captures, draft, candidates, work, out):
    captures, work = captures.resolve(strict=True), work.resolve(strict=True)
    raw = regular(work, "evidence.json").read_bytes()
    require(sha(raw) == EVIDENCE_SHA256, "wrong extract04 evidence SHA-256")
    pinned = parse(raw)
    draft_bytes, csv_bytes = draft.read_bytes(), candidates.read_bytes()
    draft = parse(draft_bytes)
    selected, ignored = selection(csv_bytes, pinned["owners"])
    packages, owners, installed_flags, files = {}, {}, {}, {}
    recipes, inventories = [], {}
    for cpv in sorted(selected):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        installed, flags, inventory = metadata(root, cpv, package, pinned["archives"][cpv])
        cases, used = records(root, cpv, package, selected[cpv], installed, inventory)
        packages[cpv] = {
            "effective_sha256": package["effective_sha256"],
            "installed_sha256": package["installed_sha256"],
            "approved": cases,
        }
        inventories[cpv] = inventory
        recipes.append({"cpv": cpv, "effective": flags})
        for owner in sorted(used):
            observed = owner_flags(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                info = pinned["owners"][cpv]
                require(
                    info["license"] == observed["LICENSE"],
                    f"{cpv}: effective LICENSE differs from pinned source",
                )
                target_sources(work, info, files)
            else:
                require(
                    installed_flags.setdefault(owner, observed) == observed,
                    f"{owner}: conflicting installed flags across captures",
                )
                info = {"license": observed["LICENSE"]}
            owners[owner] = dict(info, redistributable=False)
            if "RESTRICT" in observed:
                owners[owner]["restrict"] = observed["RESTRICT"]

    unique((owner.replace("/", "__"), owner) for owner in owners)
    issues = []
    inputs = review_notices.coverage(captures, packages, set(selected), installed_flags, issues)
    require(not issues, "\n".join(issues))
    evidence = {
        **{k: pinned[k] for k in ("source_revision", "public_revision", "part")},
        "extract_sha256": EVIDENCE_SHA256,
        "draft_sha256": sha(draft_bytes),
        "candidates_sha256": sha(csv_bytes),
        "review_required": True,
        "snapshot_checked": check_snapshot(draft, inventories),
        "packages": packages,
        "owners": owners,
        "archives": {cpv: pinned["archives"][cpv] for cpv in selected},
    }
    gaps = {
        "review_required": True,
        "ignored_rows": ignored,
        "unselected_targets": sorted(pinned["owners"].keys() - selected.keys()),
        "missing_capture_A": [r["cpv"] for r in recipes if "A" not in r["effective"]],
        "unknown_restrict": sorted(c for c in owners if "restrict" not in owners[c]),
        "shared_owners": {c: inputs[c] for c in installed_flags},
        "possible_generators": [
            [cpv, digest, path, proof["possible_generators"]]
            for cpv, package in packages.items()
            for digest, case in package["approved"].items()
            for path, proof in case["evidence"].items()
            if "possible_generators" in proof
        ],
        "target_review": {
            c: {
                "exceptions": owners[c]["exceptions"],
                "no_excerpt": pinned["archives"][c]["no_excerpt"],
                "no_terms_marker_in_excerpt": pinned["archives"][c]["no_terms_marker_in_excerpt"],
            }
            for c in selected
        },
    }
    base = [{"cpv": c, "flags": installed_flags[c]} for c in sorted(installed_flags)]
    for name, data in (
        ("evidence", evidence),
        ("recipes", recipes),
        ("base-recipes", base),
        ("gaps", gaps),
    ):
        files[name + ".json"] = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()
    out.mkdir(mode=0o700)
    for name, data in files.items():
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--captures", type=Path, required=True, help="recaptured directory")
    parser.add_argument("--draft", type=Path, required=True, help="original review_owners.py draft")
    parser.add_argument("--candidates", type=Path, required=True, help="selected candidates.csv")
    parser.add_argument("--work", type=Path, required=True, help="offline extract04.py output")
    parser.add_argument("--out", type=Path, required=True, help="new private directory")
    args = parser.parse_args()
    try:
        bind(**vars(args))
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        csv.Error,
    ) as error:
        parser.error(str(error))


if __name__ == "__main__":
    os.umask(0o077)
    main()
