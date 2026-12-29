# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 32 part 03 notice excerpts to a private capture selection offline."""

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
import review_owners as ownership
from review_owners import parse, require, sha

# Exact evidence.json produced and tested by Gentoo32Attribution03 at
# 99d7bd909fcfa174e3c356faa61285eba40daa5c. This pins the CPV set, every
# excerpt and text hash, the archive inventory, exceptions and revisions.
EXTRACTION_SHA256 = "e4b9bc0f3856ac2272da5ab9409cea8d4b91e9fe8bb0167f647ad2707d5db001"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(data, targets):
    csv_rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(csv_rows, None) == HEADER, "wrong candidates.csv header")
    selected, seen = {}, set()
    for values in csv_rows:
        require(len(values) == len(HEADER), f"bad CSV row {csv_rows.line_num}")
        cpv, case, digest, name, output = values
        require(notices.CPV.fullmatch(cpv), f"invalid CPV on row {csv_rows.line_num}")
        if cpv not in targets:
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", case)
            and ownership.SHA.fullmatch(digest)
            and name == Path(name).name
            and name.endswith(".json")
            and name.isprintable()
            and "\\" not in name
            and output,
            f"invalid selection on row {csv_rows.line_num}",
        )
        require(digest not in seen, f"duplicate selection {digest}")
        seen.add(digest)
        selected.setdefault(cpv, []).append(dict(zip(HEADER, values, strict=True)))
    require(selected, "no wave32part03 candidates")
    return selected


def checked_json(path, digest):
    require(path.is_file() and not path.is_symlink(), f"expected regular file: {path}")
    data = path.read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {path}")
    return parse(data)


def check_terms(draft, cpv, owner, info):
    entry = draft["owners"][owner]
    require(
        info["license"]
        and entry["license"] == info["license"]
        and entry["observations"].get(cpv) == info
        and "missing_restrict" not in entry
        and entry["notices"] == []
        and all(
            entry[key] is False
            for key in ("redistributable", "restrictions_reviewed", "notices_reviewed")
        ),
        f"{cpv}: inconsistent owner draft for {owner}",
    )
    flags = {"LICENSE": info["license"]}
    if info["restrict"] is not None:
        require(isinstance(info["restrict"], str), f"{owner}: invalid RESTRICT")
        flags["RESTRICT"] = info["restrict"]
    return flags


def capture_metadata(captures, package, cpv):
    """Read the exact inventory used by review_owners, including absent RESTRICT."""
    root = captures / cpv.replace("/", "__")
    records = root / "records"
    links = records / "links-bfd"
    for directory in (root, records, links):
        require(directory.is_dir() and not directory.is_symlink(), f"invalid {directory}")
    status = root / "status"
    if status.is_symlink() or status.exists():
        require(
            status.is_file() and not status.is_symlink() and status.read_text().strip() == "0",
            f"{cpv}: failed or invalid capture status",
        )
    # review_notices.coverage reads every JSON file to find the selected hashes.
    for path in links.glob("*.json"):
        require(path.is_file() and not path.is_symlink(), f"invalid record {path}")
    require(
        package["cp"] == ownership.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected unedited ownership draft",
    )
    installed = checked_json(records / "installed.json", package["installed_sha256"])
    effective = checked_json(root / "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    inventory = ownership.unique(
        (row["cpv"], ownership.terms(row)) for row in installed["packages"]
    )
    terms = ownership.terms(effective)
    if cpv in inventory:
        old = inventory[cpv]
        require(
            old["license"] == terms["license"]
            and (old["restrict"] is None or old["restrict"] == terms["restrict"]),
            f"{cpv}: installed and effective terms differ",
        )
    inventory[cpv] = terms
    return links, installed, effective, inventory


def check_target(captures, draft, cpv, rows):
    """Reconstruct just the selected draft candidates using the original resolver."""
    package = draft["packages"][cpv]
    links, installed, effective, inventory = capture_metadata(captures, package, cpv)
    shipped = {
        e["output_build_id"] for e in installed.get("target_elf", []) if e.get("output_build_id")
    }
    used = {cpv}
    selected, uncertain = {}, []
    for row in rows:
        digest, name = row["capture_sha256"], row["record"]
        rec = checked_json(links / name, digest)
        excluded = check_capture.classify(rec, cpv)
        require(excluded is None, f"{cpv}: {name}: {excluded}")
        case = ownership.candidate(rec, cpv, installed["input_owners"], inventory, shipped)
        case["record"] = name
        original = package["candidates"].get(digest)
        require(
            case == original
            and original["owners_reviewed"] is False
            and case["case_id"] == row["case_id"]
            and case["output"] == row["output"]
            and rec.get("case_id", row["case_id"]) == row["case_id"]
            and rec.get("cp", package["cp"]) == package["cp"],
            f"{cpv}: candidate mismatch for {name}",
        )
        mapping = case["input_owners"]
        for group in ("inputs", "response_files"):
            for item in rec.get(group, []):
                path = item["path"]
                owner, proof = mapping[path], case["evidence"][path]
                require(
                    item.get("owner", owner) == owner
                    and proof.get("issue") in (None, "unresolved"),
                    f"{cpv}: conflicting ownership for {path!r}",
                )
                if owner is None or "possible_generators" in proof:
                    uncertain.append([cpv, digest, group, path, proof])
                if owner is not None:
                    used.add(owner)
        # This is the notice reviewer's selection field. Never add roles.
        selected[digest] = {"input_owners": mapping}
    flags = {owner: check_terms(draft, cpv, owner, inventory[owner]) for owner in sorted(used)}
    return selected, flags, effective, uncertain


def save(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return path


def bind(args, out):
    extracted = checked_json(args.work / "evidence.json", EXTRACTION_SHA256)
    csv_data, draft_data = args.candidates.read_bytes(), args.draft.read_bytes()
    selected = selection(csv_data, extracted["owners"])
    draft = parse(draft_data)
    packages, owners, base, bindings = {}, {}, {}, {}
    recipes, uncertain = [], []
    missing_ranges, extra_archives = {}, {}
    for cpv, rows in sorted(selected.items()):
        records, flags, effective, hints = check_target(args.captures, draft, cpv, rows)
        packages[cpv] = {"approved": records}
        uncertain.extend(hints)
        target = flags.pop(cpv)
        source = extracted["owners"][cpv]
        archive = extracted["archives"][cpv]
        require(target["LICENSE"] == source["license"], f"{cpv}: effective LICENSE mismatch")
        if "A" in effective:
            primary = Path(archive["path"]).name
            names = effective["A"].split()
            require(names.count(primary) == 1, f"{cpv}: wrong compile archive")
            if len(names) > 1:
                extra_archives[cpv] = [name for name in names if name != primary]
        recipes.append({"cpv": cpv, "effective": effective})
        owners[cpv] = source | {key.lower(): value for key, value in target.items()}
        for owner, installed in flags.items():
            require(owner not in selected, f"{cpv}: cross-target owner {owner}")
            require(
                base.setdefault(owner, installed) == installed,
                f"{owner}: inconsistent installed terms across targets",
            )
            owners[owner] = {key.lower(): value for key, value in installed.items()}
        missing_ranges[cpv] = [
            name for name, member in archive["members"].items() if not member["ranges"]
        ]
        package = draft["packages"][cpv]
        bindings[cpv] = {
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "records": rows,
            "source_archive_sha256": archive["sha256"],
        }

    evidence = {
        "review_required": True,
        "packages": packages,
        "owners": owners,
        "bindings": bindings,
        "extraction_sha256": EXTRACTION_SHA256,
        "draft_sha256": sha(draft_data),
        "candidates_sha256": sha(csv_data),
        "source_revision": extracted["source_revision"],
        "public_revision": extracted["public_revision"],
        "part": extracted["part"],
    }
    base_recipes = [{"cpv": cpv, "flags": flags} for cpv, flags in sorted(base.items())]
    result = notices.review(
        argparse.Namespace(
            captures=args.captures,
            public_part=None,
            sources=args.work / "sources",
            recipes=save(out / "recipes.json", recipes),
            base_recipes=save(out / "base-recipes.json", base_recipes),
            evidence=save(out / "evidence.json", evidence),
            out=out / "stage",
        )
    )
    save(out / "draft.json", result)
    save(
        out / "gaps.json",
        {
            "review_required": True,
            "unselected_targets": sorted(extracted["owners"].keys() - selected.keys()),
            "shared_owners": {owner: result["uncovered"][owner] for owner in sorted(base)},
            "unresolved_or_generated": uncertain,
            "missing_compile_archive_list": [
                r["cpv"] for r in recipes if "A" not in r["effective"]
            ],
            "additional_compile_archives": extra_archives,
            "members_without_ranges": missing_ranges,
            "issues": result["issues"],
            "warnings": result["warnings"],
        },
    )
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--captures", type=Path, required=True, help="recaptured directory")
    parser.add_argument("--draft", type=Path, required=True, help="unedited review_owners.py JSON")
    parser.add_argument("--candidates", type=Path, required=True, help="selected CSV rows")
    parser.add_argument("--work", type=Path, required=True, help="extract_wave32part03.py output")
    parser.add_argument("--out", type=Path, required=True, help="new private directory")
    args = parser.parse_args(argv)
    try:
        require(not args.out.exists() and not args.out.is_symlink(), "expected a new --out")
        with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
            status = bind(args, Path(tmp))
            Path(tmp).rename(args.out)
        return status
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
