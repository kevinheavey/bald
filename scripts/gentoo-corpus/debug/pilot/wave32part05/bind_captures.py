# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind selected wave 32 part 05 captures to private notice evidence offline."""

import argparse
import csv
import io
import json
import posixpath
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices as notices
import review_owners as review
from review_owners import parse, require, sha

HERE = Path(__file__).resolve().parent
# targets.json and the unmodified extract05.py outputs at 2807ebcea99f.
TARGETS_SHA256 = "098e5893c081d489eea5f4abed2a934e1f1c752008f367646147f1302b0f7c28"
OWNERS_SHA256 = "89fce9f32af49c64624d10a5ef867f9857748db8392f50be93a95be5ba5e54d2"
MEMBERS_SHA256 = "2a8e1dc3039efd7f19ff4f7ba44c5fced24f57878f92ffa01d28d22bfe951ff4"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def regular(path):
    require(not path.is_symlink() and path.is_file(), f"expected regular file: {path}")
    return path


def checked(path, digest):
    data = regular(path).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {path}")
    return parse(data)


def selection(data, targets):
    reader = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests, paths = {}, set(), set(), set()
    for fields in reader:
        label = f"candidates line {reader.line_num}"
        require(len(fields) == len(HEADER), f"{label}: wrong field count")
        cpv, cid, digest, name, output = fields
        require(notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and review.SHA.fullmatch(digest)
            and name.endswith(".json")
            and Path(name).name == name
            and "\\" not in name
            and name.isprintable()
            and output,
            f"{label}: invalid identity",
        )
        require(
            cid not in ids and digest not in digests and (cpv, name) not in paths,
            f"{label}: duplicate selection",
        )
        ids.add(cid)
        digests.add(digest)
        paths.add((cpv, name))
        selected.setdefault(cpv, {})[digest] = dict(case_id=cid, record=name, output=output)
    require(selected, "no wave32part05 candidates")
    return selected


def capture_dir(root, cpv):
    folder = root / cpv.replace("/", "__")
    links = folder / "records/links-bfd"
    for path in (folder, folder / "records", links):
        require(path.is_dir() and not path.is_symlink(), f"expected directory: {path}")
    regular(folder / "effective.json")
    regular(folder / "records/installed.json")
    for path in links.glob("*.json"):
        regular(path)
    status = folder / "status"
    if status.exists() or status.is_symlink():
        require(regular(status).read_bytes().strip() == b"0", f"{cpv}: failed build")
    return folder


def check_identity(rec, cpv, cid):
    require(
        ("cpv" not in rec or rec["cpv"] == cpv)
        and ("case_id" not in rec or rec["case_id"] == cid)
        and isinstance(rec["argv0"], str)
        and rec["argv0"]
        and isinstance(rec["args"], list)
        and type(rec["exit"]) is int
        and type(rec["output_size"]) is int,
        f"{cpv}: invalid capture identity",
    )
    env = rec.get("env", {})
    category, pf = cpv.split("/")
    for key, expected in (("CATEGORY", category), ("PF", pf)):
        if key in env:
            require(env[key] == expected, f"{cpv}: wrong capture {key}")
    cwd = posixpath.normpath(rec["cwd"]) + "/"
    if cwd.startswith("/var/tmp/portage/") or not {"CATEGORY", "PF"} <= env.keys():
        require(cwd.startswith(f"/var/tmp/portage/{cpv}/"), f"{cpv}: wrong capture cwd")


def check_terms(draft, inventory, cpv, owner):
    require(notices.CPV.fullmatch(owner), f"invalid owner {owner}")
    require(owner in draft["owners"], f"{cpv}: missing draft owner {owner}")
    observed = inventory[cpv][owner]
    entry = draft["owners"][owner]
    require(
        entry["license"] == observed["license"]
        and entry["observations"][cpv] == observed
        and entry["notices"] == []
        and entry["redistributable"] is False
        and entry["restrictions_reviewed"] is False
        and entry["notices_reviewed"] is False,
        f"{cpv}: stale or reviewed owner {owner}",
    )
    restriction = observed["restrict"]
    require(observed["license"], f"{owner}: missing LICENSE")
    require(
        not observed["blocked"]
        and (isinstance(restriction, str) or (owner != cpv and restriction is None)),
        f"{owner}: blocked or invalid RESTRICT",
    )
    return observed


def check_target(folder, package, row, target):
    cpv = row["cpv"]
    flags = checked(folder / "effective.json", package["effective_sha256"])
    installed = checked(folder / "records/installed.json", package["installed_sha256"])
    require(target["license"] == row["license"], f"{cpv}: effective LICENSE mismatch")
    expected = [Path(row["file"]).name]
    require(
        flags.get("A", "").split() == expected,
        f"{cpv}: effective A differs from pinned archive",
    )
    archives = folder / "archives"
    if archives.exists() or archives.is_symlink():
        lines = regular(archives).read_text().splitlines()
        require(
            lines and all(line.split() == expected for line in lines),
            f"{cpv}: conflicting compile archives",
        )
    # scan() uses effective terms even when an installed target also exists.
    for entry in installed["packages"]:
        if entry["cpv"] == cpv:
            observed = review.terms(entry)
            require(
                observed["license"] == target["license"]
                and observed["restrict"] in (None, target["restrict"]),
                f"{cpv}: conflicting installed target terms",
            )


def collect_gaps(gaps, cpv, digest, record, case):
    for group in ("inputs", "response_files"):
        for item in record.get(group, []):
            path = item["path"]
            owner = case["input_owners"][path]
            require(
                type(item["size"]) is int and ("owner" not in item or item["owner"] == owner),
                f"{cpv}: inconsistent {group} entry",
            )
            if owner == cpv:
                continue
            use = dict(
                cpv=cpv,
                capture_sha256=digest,
                group=group,
                path=path,
                sha256=item["sha256"],
                evidence=case["evidence"][path],
            )
            if owner is None:
                gaps["unresolved"].append(use)
            else:
                gaps["shared_owners"].setdefault(owner, {"uses": []})["uses"].append(use)


def captures(root, draft, selected, targets):
    """Recompute selected proposals without requiring unrelated batch directories."""
    missing = selected.keys() - draft["packages"].keys()
    require(not missing, f"missing draft packages: {sorted(missing)}")
    folders = {cpv: capture_dir(root, cpv) for cpv in selected}
    fresh, inventory = review.scan(root, selected)
    packages, terms = {}, {}
    gaps = {"review_required": True, "targets": {}, "shared_owners": {}, "unresolved": []}
    for cpv in sorted(selected):
        folder = folders[cpv]
        old = draft["packages"][cpv]
        new = fresh["packages"][cpv]
        for key in ("cp", "installed_sha256", "effective_sha256", "approved"):
            require(old[key] == new[key], f"{cpv}: draft {key} mismatch")
        row = targets[cpv]
        terms[cpv] = check_terms(draft, inventory, cpv, cpv)
        check_target(folder, old, row, terms[cpv])

        gaps["targets"][cpv] = {
            "effective_sha256": old["effective_sha256"],
            "installed_sha256": old["installed_sha256"],
            "archive": row["file"],
            "archive_sha256": row["sha256"],
            "records": selected[cpv],
        }
        # 'approved' is review_notices.coverage's selection key. Never issue a role.
        subset = {}
        packages[cpv] = {"approved": subset}
        for digest, identity in sorted(selected[cpv].items()):
            label = f"{cpv} {identity['record']}"
            record = checked(folder / "records/links-bfd" / identity["record"], digest)
            check_identity(record, cpv, identity["case_id"])
            case = new["candidates"].get(digest)
            require(
                case
                and case == old["candidates"].get(digest)
                and all(case[k] == v for k, v in identity.items()),
                f"{label}: candidate identity or ownership mismatch",
            )
            subset[digest] = {"input_owners": case["input_owners"]}
            collect_gaps(gaps, cpv, digest, record, case)

    for owner, shared in gaps["shared_owners"].items():
        require(owner not in selected, f"cross-target owner {owner}")
        for cpv in sorted({use["cpv"] for use in shared["uses"]}):
            info = check_terms(draft, inventory, cpv, owner)
            require(terms.setdefault(owner, info) == info, f"{owner}: conflicting terms")
        shared["missing"] = ["upstream attribution", "license texts"]
        if terms[owner]["restrict"] is None:
            shared["missing"].append("RESTRICT")

    # The batch snapshot also hashes installed inventories of unselected CPVs.
    require(review.SHA.fullmatch(draft["snapshot"]), "invalid ownership snapshot")
    gaps["batch_snapshot_checked"] = inventory.keys() == draft["packages"].keys()
    if gaps["batch_snapshot_checked"]:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        actual = sha(json.dumps([body, inventory], sort_keys=True).encode())
        require(actual == draft["snapshot"], "stale ownership snapshot")
    return packages, terms, gaps


def bind(args):
    targets = {r["cpv"]: r for r in checked(HERE / "targets.json", TARGETS_SHA256)}
    draft = regular(args.draft).read_bytes()
    csv_data = regular(args.candidates).read_bytes()
    selected = selection(csv_data, targets)
    packages, terms, gaps = captures(args.captures, parse(draft), selected, targets)
    gaps.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))

    sources = checked(args.work / "owners.json", OWNERS_SHA256)["owners"]
    members = checked(args.work / "members.json", MEMBERS_SHA256)["members"]
    owners, recipes, base = {}, [], []
    for cpv, info in sorted(terms.items()):
        flags = {"LICENSE": info["license"]}
        if info["restrict"] is not None:
            flags["RESTRICT"] = info["restrict"]
        entry = owners[cpv] = dict(
            license=info["license"], restrict=info["restrict"], redistributable=False
        )
        if cpv not in selected:
            base.append({"cpv": cpv, "flags": flags})
            continue
        recipes.append({"cpv": cpv, "effective": flags})
        source = sources[cpv]
        require(source["license"] == entry["license"], f"{cpv}: source LICENSE mismatch")
        for item in [*source["upstream"], *source["texts"].values()]:
            notices.checked(args.work, item["path"], item["sha256"])
        entry.update(source)
        gaps["targets"][cpv].update(
            exceptions=source["exceptions"],
            member_gaps=Counter(r["gap"] for r in members[cpv].values() if "gap" in r),
        )

    evidence = {"review_required": True, "packages": packages, "owners": owners}
    return {
        "evidence.json": evidence,
        "recipes.json": recipes,
        "base-recipes.json": base,
        "gaps.json": gaps,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name, label, help_text in (
        ("captures", "DIR", "recaptured directory containing category__pf folders"),
        ("draft", "FILE", "unedited private review_owners.py JSON"),
        ("candidates", "FILE", "selected candidate rows in CSV format"),
        ("work", "DIR", "verified extract05.py output and notice source root"),
        ("out", "NEWDIR", "new private directory for evidence, recipe fields and gaps"),
    ):
        parser.add_argument(
            "--" + name, type=Path, required=True, metavar=label, help=help_text
        )
    args = parser.parse_args(argv)
    try:
        out = args.out
        require(not out.exists() and not out.is_symlink(), f"destination exists: {out}")
        result = bind(args)
        out.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
            for name, data in result.items():
                path = Path(tmp) / name
                path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
                path.chmod(0o600)
            Path(tmp).rename(out)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, csv.Error) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
