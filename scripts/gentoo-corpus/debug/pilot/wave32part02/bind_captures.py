# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard"]
# ///
"""Bind selected private wave 32 part 02 captures to pinned notice evidence."""

import argparse
import csv
import io
import json
import os
import posixpath
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import review_notices as notices
import review_owners as owners
from review_owners import require, sha

# Gentoo32Attribution02 6268f378b2a72c3cf999a0e7bd8c090fdb286c60.
TARGETS = "10abdd3c613f42cd387a78378c538afeac5367a9f65a1fe6125fdef4b48fe36d"
OWNERS = "5cd424b758c0067d39b027482463f9c72592ba298178566ef2f3c76d7a9bdccf"
INVENTORY = "0350844bab7f56c38bbd731156fb37ee39b26409a34d7bd06a34ed382d3899c3"
FIELDS = ["cpv", "case_id", "capture_sha256", "record", "output"]


def checked(path, digest):
    require(path.is_file() and not path.is_symlink(), f"expected regular file: {path}")
    data = path.read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {path}")
    return owners.parse(data)


def select(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == FIELDS, "invalid candidates header")
    selected, ids, digests = {}, set(), set()
    skipped = 0
    for row in rows:
        require(len(row) == len(FIELDS), f"invalid candidates row {rows.line_num}")
        cpv, cid, digest, record, output = row
        require(notices.CPV.fullmatch(cpv), f"invalid CPV on row {rows.line_num}")
        if cpv not in targets:
            skipped += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", record, re.ASCII)
            and output
            and "\0" not in output,
            f"invalid candidate on row {rows.line_num}",
        )
        require(cid not in ids and digest not in digests, f"duplicate candidate: {cid}")
        ids.add(cid)
        digests.add(digest)
        selected.setdefault(cpv, []).append(dict(zip(FIELDS, row, strict=True)))
    require(selected, "no wave32part02 candidates")
    return selected, skipped


def check_link(folder, row, package, installed, inventory, shipped):
    cpv, digest = row["cpv"], row["capture_sha256"]
    require(digest in package["candidates"], f"{cpv}: capture absent from draft: {digest}")
    link = checked(folder / row["record"], digest)
    require(
        type(link["exit"]) is int
        and type(link["output_size"]) is int
        and not link.get("output_error")
        and isinstance(link["argv0"], str)
        and link["argv0"]
        and isinstance(link["args"], list),
        f"{cpv}: invalid link metadata",
    )
    case = owners.candidate(link, cpv, installed["input_owners"], inventory, shipped)
    case["record"] = row["record"]
    require(
        case == package["candidates"][digest]
        and case["case_id"] == row["case_id"]
        and case["output"] == row["output"],
        f"{cpv}: candidate or ownership mismatch for {digest}",
    )
    category, pf = cpv.split("/")
    env = link.get("env", {})
    cwd = posixpath.normpath(case["cwd"]) + "/"
    require(
        cwd.startswith(f"/var/tmp/portage/{cpv}/")
        and env.get("CATEGORY", category) == category
        and env.get("PF", pf) == pf
        and link.get("cp", package["cp"]) == package["cp"]
        and link.get("cpv", cpv) == cpv
        and link.get("case_id", case["case_id"]) == case["case_id"],
        f"{cpv}: inconsistent capture identity",
    )
    return link, case


def check_terms(draft, cpv, owner, terms):
    entry = draft["owners"].get(owner, {})
    require(
        entry.get("observations", {}).get(cpv) == terms
        and entry["license"] == terms["license"]
        and entry["redistributable"] is False
        and entry["restrictions_reviewed"] is False
        and entry["notices_reviewed"] is False
        and entry["notices"] == [],
        f"{cpv}: inconsistent ownership draft for {owner}",
    )
    require(terms["license"], f"{owner}: missing LICENSE")
    restrictions = terms["restrict"]
    require(restrictions is None or isinstance(restrictions, str), f"{owner}: invalid RESTRICT")


def read_package(captures, cpv, package):
    require(
        package["approved"] == {} and package["cp"] == owners.cp(cpv),
        f"{cpv}: expected an unedited ownership draft",
    )
    root = captures / cpv.replace("/", "__")
    records = root / "records"
    folder = records / "links-bfd"
    # The notice reviewer scans every JSON file in a selected directory.
    for path in (root, records, folder):
        require(path.is_dir() and not path.is_symlink(), f"invalid directory: {path}")
    for path in folder.glob("*.json"):
        require(path.is_file() and not path.is_symlink(), f"invalid capture: {path}")
    installed = checked(records / "installed.json", package["installed_sha256"])
    effective = checked(root / "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    # Empty maps and lists iterate alike. A malformed VDB inventory must not
    # look like an empty one when all selected paths resolve in the build tree.
    require(
        isinstance(installed["packages"], list)
        and isinstance(installed["input_owners"], dict)
        and isinstance(installed.get("target_elf", []), list),
        f"{cpv}: invalid installed inventory",
    )
    base = owners.unique((p["cpv"], owners.terms(p)) for p in installed["packages"])
    actual = owners.terms(effective)
    require(cpv not in base or base[cpv] == actual, f"{cpv}: installed terms conflict")
    base[cpv] = actual
    return folder, installed, base, effective


def input_gaps(row, link, case, shared, unresolved):
    cpv = row["cpv"]
    for group in ("inputs", "response_files"):
        for item in link.get(group, []):
            path = item["path"]
            owner = case["input_owners"][path]
            require(
                type(item["size"]) is int and item.get("owner", owner) == owner,
                f"{cpv}: invalid {group} metadata for {path!r}",
            )
            if owner == cpv:
                continue
            proof = case["evidence"][path]
            detail = {
                "cpv": cpv,
                "capture_sha256": row["capture_sha256"],
                "group": group,
                "path": path,
                "sha256": item["sha256"],
                "evidence": proof,
            }
            if owner is None:
                require(proof["issue"] == "unresolved", f"{cpv}: {path!r}: {proof['issue']}")
                unresolved.append(detail)
            else:
                shared.setdefault(owner, []).append(detail)


def bind(captures, draft, selected, targets, source):
    packages, terms, inventory = {}, {}, {}
    shared, unresolved, missing_archives = {}, [], []
    for cpv, rows in sorted(selected.items()):
        require(cpv in draft["packages"], f"{cpv}: absent from ownership draft")
        package = draft["packages"][cpv]
        folder, installed, base, effective = read_package(captures, cpv, package)
        inventory[cpv] = base
        require(base[cpv]["license"] == source[cpv]["license"], f"{cpv}: source LICENSE mismatch")
        if "A" in effective:
            require(
                effective["A"].split() == [Path(targets[cpv]["file"]).name],
                f"{cpv}: archive selection mismatch",
            )
        else:
            missing_archives.append(cpv)
        shipped = {
            e["output_build_id"]
            for e in installed.get("target_elf", [])
            if e.get("output_build_id")
        }
        # 'approved' is the notice reviewer's selection key. No role or
        # ownership attestation is supplied, even for a clean draft.
        chosen = {}
        packages[cpv] = {
            "approved": chosen,
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "source": {k: targets[cpv][k] for k in ("file", "size", "sha256", "members_sha256")},
        }
        used = {cpv}
        for row in rows:
            link, case = check_link(folder, row, package, installed, base, shipped)
            mapping = case["input_owners"]
            chosen[row["capture_sha256"]] = {"input_owners": mapping}
            input_gaps(row, link, case, shared, unresolved)
            used.update(o for o in mapping.values() if o is not None)
        for owner in sorted(used):
            require(
                owner == cpv or (owner in base and owner not in selected),
                f"{cpv}: invalid base owner {owner}",
            )
            info = base[owner]
            check_terms(draft, cpv, owner, info)
            require(terms.setdefault(owner, info) == info, f"{owner}: conflicting installed terms")

    # A mixed batch need not have the other packages' capture trees locally.
    # In that case compare individual hashes, observations and candidates only.
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        snapshot = sha(json.dumps([body, inventory], sort_keys=True).encode())
        require(snapshot == draft["snapshot"], "ownership snapshot mismatch")

    recipes, base_recipes, evidence = [], [], {}
    for cpv, info in sorted(terms.items()):
        flags = {"LICENSE": info["license"]}
        entry = dict(source[cpv]) if cpv in selected else {"license": info["license"]}
        if info["restrict"] is not None:
            flags["RESTRICT"] = entry["restrict"] = info["restrict"]
        evidence[cpv] = dict(entry, redistributable=False)
        if cpv in selected:
            recipes.append({"cpv": cpv, "effective": flags})
        else:
            base_recipes.append({"cpv": cpv, "flags": flags})

    gaps = {
        "review_required": True,
        "shared_owners": shared,
        "unresolved_inputs": unresolved,
        "missing_archive_list": missing_archives,
        "unknown_restrict": sorted(c for c, t in terms.items() if t["restrict"] is None),
        "blocked": {c: t["blocked"] for c, t in terms.items() if t["blocked"]},
    }
    return {
        "recipes.json": recipes,
        "base-recipes.json": base_recipes,
        "evidence.json": {
            "review_required": True,
            "owners": evidence,
            "packages": packages,
            "selected": selected,
            "snapshot_checked": complete,
        },
        "gaps.json": gaps,
    }


def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def stage(args):
    out = args.out
    require(not out.exists() and not out.is_symlink(), f"destination exists: {out}")
    targets = {r["cpv"]: r for r in checked(HERE / "targets.json", TARGETS)}
    selected, skipped = select(args.candidates.read_bytes(), targets)
    source = checked(args.work / "owners.json", OWNERS)["owners"]
    checked(args.work / "inventory.json", INVENTORY)
    data = args.draft.read_bytes()
    draft = owners.parse(data)
    require(owners.SHA.fullmatch(draft["snapshot"]), "invalid ownership snapshot")
    files = bind(args.captures, draft, selected, targets, source)
    files["evidence.json"]["draft_sha256"] = sha(data)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        root = Path(tmp)
        for name, value in files.items():
            write(root / name, value)
        review = notices.review(
            argparse.Namespace(
                recipes=root / "recipes.json",
                base_recipes=root / "base-recipes.json",
                captures=args.captures,
                sources=args.work,
                evidence=root / "evidence.json",
                public_part=None,
                out=root / "notice-stage",
            )
        )
        write(root / "draft.json", review)
        require(not out.exists() and not out.is_symlink(), f"destination exists: {out}")
        root.rename(out)
    gaps = files["gaps.json"]
    print(
        json.dumps(
            {
                "review_required": True,
                "targets": len(selected),
                "records": sum(map(len, selected.values())),
                "skipped": skipped,
                "shared_owners": len(gaps["shared_owners"]),
                "missing_archive_list": len(gaps["missing_archive_list"]),
                "issues": len(review["issues"]),
            }
        )
    )
    return int(bool(review["issues"] or gaps["missing_archive_list"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for key, help_text in (
        ("captures", "recaptured root, containing category__pf directories"),
        ("draft", "unedited review_owners.py JSON draft"),
        ("candidates", "CSV selection, possibly including other parts"),
        ("work", "read-only extract_wave32part02.py output directory"),
        ("out", "new private review directory"),
    ):
        parser.add_argument("--" + key, type=Path, required=True, help=help_text)
    try:
        return stage(parser.parse_args(argv))
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    sys.exit(main())
