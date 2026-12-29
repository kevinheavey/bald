"""Bind selected wave 32 part 07 captures to a private notice draft, offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices as notices
import review_owners as owners
from review_owners import parse, require, sha

# Exact extract07.py outputs at 3d2d5a2c4ba3e181ec76518099befaf0ea159e22.
# The two pins cover the owner list, source revisions, inventories and every
# excerpt/text path and digest. The notice reviewer checks the selected bytes.
EVIDENCE = "44401f3168f0ac286f517140c587dd8a9b4497a94745dcf1c426135598304486"
ARCHIVES = "7657aebd6682cb0b66912beeddbca73859f6cb9b7bcbf81c80909536f168ed9e"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(data, targets):
    reader = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(reader, None) == HEADER, "wrong candidates.csv header")
    selected, skipped = {}, set()
    ids, digests = set(), set()
    for row in reader:
        require(len(row) == len(HEADER), f"invalid CSV row {reader.line_num}")
        cpv, cid, digest, record, output = row
        require(notices.CPV.fullmatch(cpv), f"invalid CPV at row {reader.line_num}")
        if cpv not in targets:
            skipped.add(cpv)
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", record, re.ASCII)
            and output
            and "\0" not in output,
            f"invalid selection at row {reader.line_num}",
        )
        require(cid not in ids and digest not in digests, f"duplicate selection {cid}")
        ids.add(cid)
        digests.add(digest)
        selected.setdefault(cpv, {})[digest] = (cid, record, output)
    require(selected, "no wave32part07 candidates")
    return selected, sorted(skipped)


def observation(draft, cpv, owner, flags):
    info = owners.terms(flags)
    entry = draft["owners"][owner]
    require(
        notices.CPV.fullmatch(owner)
        and info["license"]
        and entry["license"] == info["license"]
        and entry["observations"][cpv] == info,
        f"{cpv}: inconsistent LICENSE or RESTRICT observation for {owner}",
    )
    require(
        entry["notices"] == []
        and all(
            entry[k] is False
            for k in ("redistributable", "notices_reviewed", "restrictions_reviewed")
        ),
        f"{owner}: expected an unedited owner draft",
    )
    require(
        not info["blocked"]
        and (isinstance(info["restrict"], str) or (cpv != owner and "RESTRICT" not in flags)),
        f"{cpv}: blocked or invalid RESTRICT for {owner}",
    )
    return info


def read_package(root, cpv, package):
    """Read the exact metadata hashed by review_owners.scan for this target."""
    folder = cpv.replace("/", "__")

    def read(name):
        return check_capture.regular(root, f"{folder}/{name}").read_bytes()

    require(
        package["cp"] == owners.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected the original package draft",
    )
    status = root / folder / "status"
    if status.exists() or status.is_symlink():
        require(read("status").strip() == b"0", f"{cpv}: failed build")
    effective = read("effective.json")
    installed = read("records/installed.json")
    require(
        sha(effective) == package["effective_sha256"]
        and sha(installed) == package["installed_sha256"],
        f"{cpv}: stale effective or installed evidence",
    )
    flags, inst = parse(effective), parse(installed)
    require(
        inst["target"] == cpv and isinstance(inst["input_owners"], dict),
        f"{cpv}: invalid installed target or owner map",
    )
    packages = owners.unique((p["cpv"], p) for p in inst["packages"])
    # collect.py can also see a previously installed copy of the target.
    if cpv in packages:
        for key in ("LICENSE", "RESTRICT"):
            if key in packages[cpv]:
                require(
                    packages[cpv][key].strip() == flags[key].strip(),
                    f"{cpv}: conflicting installed {key}",
                )
    packages[cpv] = flags
    shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
    links = root / folder / "records/links-bfd"
    # review_notices scans siblings for duplicate digests. Reject links and
    # special files before it reads anything outside the selected filenames.
    require(links.resolve(strict=True) == links and links.is_dir(), f"{cpv}: unsafe links-bfd")
    for path in links.glob("*.json"):
        check_capture.regular(root, path.relative_to(root))
    return packages, inst["input_owners"], shipped, links


def check_link(cpv, digest, row, candidate, packages, installed, shipped, links):
    cid, name, output = row
    raw = check_capture.regular(links, name).read_bytes()
    require(sha(raw) == digest, f"{cpv}: raw capture SHA-256 mismatch for {name}")
    rec = parse(raw)
    require(check_capture.classify(rec, cpv) is None, f"{cpv}: ineligible link {name}")
    require(
        isinstance(rec["args"], list)
        and isinstance(rec["argv0"], str)
        and type(rec["output_size"]) is int,
        f"{cpv}: invalid link fields for {name}",
    )
    fresh = owners.candidate(rec, cpv, installed, packages, shipped)
    require(
        fresh["case_id"] == cid == rec.get("case_id", cid)
        and fresh["output"] == output
        and rec.get("cp", owners.cp(cpv)) == owners.cp(cpv),
        f"{cpv}: case identity or output mismatch for {name}",
    )
    require(
        candidate == dict(fresh, record=name) and candidate["owners_reviewed"] is False,
        f"{cpv}: stale candidate or input owners for {name}",
    )
    mapping = fresh["input_owners"]
    for item in rec["inputs"] + rec.get("response_files", []):
        require(type(item["size"]) is int, f"{cpv}: invalid size for {item['path']!r}")
        owner = mapping[item["path"]]
        require(
            owner and item.get("owner", owner) == owner,
            f"{cpv}: unresolved or conflicting input owner for {item['path']!r}",
        )
    return dict(case_id=cid, record=name, output=output, input_owners=mapping)


def base_inputs(shared, evidence, gaps):
    base = []
    for owner, seen in sorted(shared.items()):
        # Never let another target's installed record fill a missing RESTRICT.
        known = {v["restrict"] for v in seen.values()} - {None}
        require(len(known) <= 1, f"{owner}: conflicting installed RESTRICT")
        missing = sorted(c for c, v in seen.items() if v["restrict"] is None)
        # Each observation has already matched this owner's one draft LICENSE.
        expression = next(iter(seen.values()))["license"]
        flags = {"LICENSE": expression}
        evidence[owner] = dict(license=expression, redistributable=False)
        if not missing:
            flags["RESTRICT"] = evidence[owner]["restrict"] = known.pop()
        base.append(dict(cpv=owner, flags=flags))
        gaps[owner] = {
            "missing": "independent installed-owner attribution and license texts",
            "missing_restrict_for": missing,
            "observations": seen,
        }
    return base


def bind(args, dest):
    source = parse(notices.checked(args.work, "evidence.json", EVIDENCE))
    archives = parse(notices.checked(args.work, "archives.json", ARCHIVES))
    raw_csv, raw_draft = args.candidates.read_bytes(), args.draft.read_bytes()
    selected, skipped = selection(raw_csv, source["owners"])
    draft = parse(raw_draft)
    require(owners.SHA.fullmatch(draft["snapshot"]), "expected review_owners.py draft")
    root = args.captures.resolve(strict=True)
    packages, evidence, targets, shared = {}, {}, [], {}
    inventory = {}
    gaps = {
        "review_required": True,
        "targets": {},
        "shared_owners": {},
        "whole_snapshot_checked": selected.keys() == draft["packages"].keys(),
        "skipped_cpvs": skipped,
    }

    for cpv, rows in sorted(selected.items()):
        require(cpv in draft["packages"], f"{cpv}: package absent from draft")
        package = draft["packages"][cpv]
        flags, installed, shipped, links = read_package(root, cpv, package)
        # "approved" is the notice reviewer's selection key. Never assign roles
        # or attest that these owner suggestions have been reviewed.
        chosen, hints = {}, {}
        packages[cpv] = dict(
            approved=chosen,
            installed_sha256=package["installed_sha256"],
            effective_sha256=package["effective_sha256"],
        )
        used = {cpv}
        for digest, row in sorted(rows.items()):
            require(digest in package["candidates"], f"{cpv}: capture absent from draft {digest}")
            candidate = package["candidates"][digest]
            case = check_link(cpv, digest, row, candidate, flags, installed, shipped, links)
            chosen[digest] = case
            used.update(case["input_owners"].values())
            for path, proof in candidate["evidence"].items():
                if "possible_generators" in proof:
                    hints[path] = proof["possible_generators"]
        for owner in sorted(used):
            info = observation(draft, cpv, owner, flags[owner])
            if owner != cpv:
                require(owner not in selected, f"{cpv}: cross-target owner {owner}")
                shared.setdefault(owner, {})[cpv] = info

        archive = archives[cpv]
        if gaps["whole_snapshot_checked"]:
            inventory[cpv] = {name: owners.terms(row) for name, row in flags.items()}
        effective = flags[cpv]
        info = source["owners"][cpv]
        require(
            effective["LICENSE"].strip() == info["license"],
            f"{cpv}: effective LICENSE differs from pinned source",
        )
        if "A" in effective:
            require(
                effective["A"].split() == [archive["file"]],
                f"{cpv}: compile A differs from pinned archive",
            )
        targets.append(dict(cpv=cpv, effective=effective))
        evidence[cpv] = dict(info, restrict=effective["RESTRICT"], redistributable=False)
        gaps["targets"][cpv] = {
            "archive": {k: archive[k] for k in ("file", "sha256", "size", "url")},
            "missing_compile_A": "A" not in effective,
            "possible_generators": hints,
            "no_notice_ranges": sorted(k for k, v in archive["members"].items() if not v["ranges"]),
            "review": info["exceptions"],
        }

    # The snapshot includes *all* installed packages of *all* draft targets.
    # A mixed batch need not make other parts' capture directories available.
    if gaps["whole_snapshot_checked"]:
        snapshot = draft.pop("snapshot")
        require(
            sha(json.dumps([draft, inventory], sort_keys=True).encode()) == snapshot,
            "review_owners.py snapshot mismatch",
        )
    base = base_inputs(shared, evidence, gaps["shared_owners"])

    def write(name, value):
        path = dest / name
        path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        return path

    evidence = dict(
        source,
        owners=evidence,
        packages=packages,
        review_required=True,
        draft_sha256=sha(raw_draft),
        candidates_sha256=sha(raw_csv),
        evidence_sha256=EVIDENCE,
        archives_sha256=ARCHIVES,
    )
    review = notices.review(
        argparse.Namespace(
            recipes=write("recipes.json", targets),
            base_recipes=write("base-recipes.json", base),
            evidence=write("evidence.json", evidence),
            sources=args.work / "sources",
            captures=root,
            public_part=None,
            out=dest / "notice-stage",
        )
    )
    require(
        review["review_required"] is True
        and review["owners"].keys() == evidence["owners"].keys()
        and all(row["redistributable"] is False for row in review["owners"].values()),
        "expected an unapproved notice draft for the selected owners",
    )
    require(
        set(review["uncovered"]) == set(shared)
        and all(issue.partition(":")[0] in shared for issue in review["issues"]),
        f"unexpected notice coverage issues: {review['issues']}",
    )
    write("notice-draft.json", review)
    write("gaps.json", gaps)
    return dict(
        targets=len(selected),
        captures=sum(map(len, selected.values())),
        shared_owners=len(shared),
        review_required=True,
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for option, help_text in (
        ("captures", "recaptured directory containing category__pf directories"),
        ("draft", "original private review_owners.py JSON"),
        ("candidates", "CSV selection with header " + ",".join(HEADER)),
        ("work", "offline extract07.py output with evidence.json, archives.json and sources/"),
        ("out", "new private directory for draft evidence, notices and gaps"),
    ):
        parser.add_argument("--" + option, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        require(not args.out.exists() and not args.out.is_symlink(), "expected a new --out")
        args.out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
            result = bind(args, Path(tmp))
            Path(tmp).rename(args.out)
        print(json.dumps(result, sort_keys=True))
    except (OSError, ValueError, KeyError, TypeError, AttributeError, csv.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    main()
