"""Bind selected raw GNU links to wave32part06's private notice evidence."""

import argparse
import csv
import json
import os
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import check_capture
import review_notices as notices
import review_owners as owners
from review_owners import parse, require, sha, unique

# Gentoo32Attribution06 8e27b90b945a922a75e974360c058dcb51ece27b and its
# byte-for-byte offline extraction. Verify both manifests before using any paths.
TARGETS = "27141e9c4e34489b18694299fc02fac95241e1bea2dc3e31039020bfebf4723f"
OWNERS = "f3cb1f1eb01f998ff9fad455a003cd2dd8ec51b31b2fae241e39163523118a48"
MEMBERS = "34f26b6dcbf76ab91bd50c847aca5fb354085098a022243e0eeb09b093f75c0f"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def select(path, targets):
    selected, ids, hashes, records = {}, set(), set(), set()
    ignored = 0
    with path.open(encoding="utf-8", newline="") as stream:
        rows = csv.reader(stream, strict=True)
        require(next(rows, None) == HEADER, "wrong candidates.csv header")
        for row in rows:
            require(len(row) == len(HEADER), f"bad CSV row {rows.line_num}")
            cpv, cid, digest, record, output = row
            require(notices.CPV.fullmatch(cpv), f"invalid candidate CPV {cpv}")
            if cpv not in targets:
                ignored += 1
                continue
            require(
                re.fullmatch("[0-9a-f]{24}", cid)
                and owners.SHA.fullmatch(digest)
                and re.fullmatch(r"[\w+-][\w.+-]*\.json", record, re.ASCII)
                and output
                and output.isprintable(),
                f"invalid candidate for {cpv} at row {rows.line_num}",
            )
            require(
                cid not in ids and digest not in hashes and (cpv, record) not in records,
                f"duplicate selection for {cpv} {record}",
            )
            ids.add(cid)
            hashes.add(digest)
            records.add((cpv, record))
            selected.setdefault(cpv, {})[digest] = {
                "case_id": cid,
                "record": record,
                "output": output,
            }
    require(selected, "no selected targets in this part")
    return selected, ignored


def checked_json(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"{root.name}/{name}: SHA-256 mismatch")
    return parse(raw)


def verify_record(root, cpv, digest, row, package, installed, inventory, shipped):
    label = f"{cpv} {row['record']}"
    record = checked_json(root, "records/links-bfd/" + row["record"], digest)
    reason = check_capture.classify(record, cpv)
    require(reason is None, f"{label}: {reason}")
    require(
        isinstance(record["argv0"], str)
        and record["argv0"]
        and isinstance(record["args"], list)
        and type(record["output_size"]) is int,
        f"{label}: invalid linker invocation",
    )
    case = owners.candidate(record, cpv, installed, inventory, shipped)
    case["record"] = row["record"]
    require(
        all(case[key] == value for key, value in row.items())
        and record.get("case_id", case["case_id"]) == case["case_id"]
        and record.get("cp", package["cp"]) == package["cp"],
        f"{label}: link identity mismatch",
    )
    require(
        package["candidates"].get(digest) == case,
        f"{label}: stale or edited candidate, inputs or ownership",
    )
    sizes = {}
    for item in record["inputs"] + record.get("response_files", []):
        path = item["path"]
        owner = case["input_owners"][path]
        require(
            item.get("owner", owner) == owner
            and type(item["size"]) is int
            and sizes.setdefault(item["sha256"], item["size"]) == item["size"],
            f"{label}: inconsistent input {path!r}",
        )
    return case


def verify_owner(draft, cpv, owner, terms):
    require(
        notices.CPV.fullmatch(owner) and (owner == cpv or owner not in draft["packages"]),
        f"{cpv}: invalid or cross-target owner {owner}",
    )
    entry = draft["owners"][owner]
    require(
        entry["observations"][cpv] == terms
        and entry["license"] == terms["license"]
        and terms["license"]
        and entry["redistributable"] is False
        and entry["restrictions_reviewed"] is False
        and entry["notices_reviewed"] is False
        and entry["notices"] == []
        and "missing_restrict" not in entry,
        f"{cpv}: inconsistent or reviewed owner {owner}",
    )
    require(
        terms["restrict"] is None or isinstance(terms["restrict"], str),
        f"{cpv}: invalid RESTRICT for {owner}",
    )


def verify(captures, draft, selected):
    """Recompute ownership for just the selected records and their owners."""
    packages, observations, inventory, effective = {}, {}, {}, {}
    audit = {"capture_metadata": {}, "unresolved_paths": [], "possible_generators": []}
    require(owners.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    captures = captures.resolve(strict=True)
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        require(
            package["cp"] == owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft",
        )
        inst = checked_json(root, "records/installed.json", package["installed_sha256"])
        require(inst["target"] == cpv, f"{cpv}: installed target mismatch")
        flags = checked_json(root, "effective.json", package["effective_sha256"])
        audit["capture_metadata"][cpv] = {
            key: package[key] for key in ("installed_sha256", "effective_sha256")
        }
        effective[cpv] = flags
        base = unique((p["cpv"], owners.terms(p)) for p in inst["packages"])
        target = owners.terms(flags)
        if cpv in base:
            previous = base[cpv]
            require(
                previous["license"] == target["license"]
                and previous["restrict"] in (None, target["restrict"]),
                f"{cpv}: installed and effective terms differ",
            )
        base[cpv] = target
        inventory[cpv] = base
        shipped = {
            e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")
        }
        # review_notices reads every *.json here when looking for a selected digest.
        for path in (root / "records/links-bfd").glob("*.json"):
            check_capture.regular(root, path.relative_to(root))
        bindings = {}
        used = {cpv}
        for digest, row in sorted(rows.items()):
            case = verify_record(
                root, cpv, digest, row, package, inst["input_owners"], base, shipped
            )
            for path, owner in case["input_owners"].items():
                proof = case["evidence"][path]
                if owner is None:
                    audit["unresolved_paths"].append([cpv, digest, path, proof])
                else:
                    used.add(owner)
                if "possible_generators" in proof:
                    audit["possible_generators"].append([cpv, digest, path, proof])
            bindings[digest] = {"input_owners": case["input_owners"]}
        # The notice reader calls this lookup "approved". No roles or attestations.
        packages[cpv] = {"approved": bindings}
        for owner in sorted(used):
            terms = base[owner]
            verify_owner(draft, cpv, owner, terms)
            observations.setdefault(owner, {})[cpv] = terms

    # The snapshot includes installed inventories even for unrelated packages.
    # Do not require access to the rest of a mixed batch for a subset.
    audit["snapshot_checked"] = selected.keys() == draft["packages"].keys()
    if audit["snapshot_checked"]:
        body = draft.copy()
        snapshot = body.pop("snapshot")
        require(
            sha(json.dumps([body, inventory], sort_keys=True).encode()) == snapshot,
            "stale draft snapshot",
        )
    return packages, observations, effective, audit


def write(root, name, value):
    path = root / name
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    return path


def stage(args, out):
    targets = unique((t["cpv"], t) for t in parse(notices.checked(HERE, "targets.json", TARGETS)))
    source = parse(notices.checked(args.work, "owners.json", OWNERS))["owners"]
    members = parse(notices.checked(args.work, "members.json", MEMBERS))
    selected, ignored = select(args.candidates, targets)
    raw = args.draft.read_bytes()
    draft = parse(raw)
    packages, observations, effective, audit = verify(args.captures, draft, selected)
    recipes, base, evidence, unmarked = [], [], {}, {}
    for owner, by_target in sorted(observations.items()):
        terms = next(iter(by_target.values()))
        require(
            all(t == terms for t in by_target.values()), f"{owner}: conflicting installed terms"
        )
        if owner in selected:
            info = source[owner].copy()
            require(terms["license"] == info["license"], f"{owner}: effective LICENSE mismatch")
            flags = {k: v for k, v in effective[owner].items() if k in ("A", "LICENSE", "RESTRICT")}
            if "A" in flags:
                require(
                    flags["A"].split() == [Path(targets[owner]["file"]).name],
                    f"{owner}: source archive mismatch",
                )
            recipes.append({"cpv": owner, "effective": flags})
            unmarked[owner] = [p for p, item in members[owner].items() if not item["lines"]]
        else:
            # Installed terms alone supply neither a grant nor upstream notices.
            info = {"license": terms["license"]}
            flags = {"LICENSE": terms["license"]}
            if terms["restrict"] is not None:
                flags["RESTRICT"] = terms["restrict"]
            base.append({"cpv": owner, "flags": flags})
        if terms["restrict"] is not None:
            info["restrict"] = terms["restrict"]
        evidence[owner] = info

    notice_evidence = {"review_required": True, "packages": packages, "owners": evidence}
    report = notices.review(
        argparse.Namespace(
            recipes=write(out, "recipes.json", recipes),
            base_recipes=write(out, "base-recipes.json", base),
            captures=args.captures,
            sources=args.work,
            public_part=None,
            evidence=write(out, "notice-evidence.json", notice_evidence),
            out=out / "notice-stage",
        )
    )
    write(out, "notice-draft.json", report)
    write(
        out,
        "gaps.json",
        {
            **audit,
            "review_required": True,
            "draft_sha256": sha(raw),
            "selected": selected,
            "ignored_rows": ignored,
            "unselected_targets": sorted(targets.keys() - selected.keys()),
            "missing_archive_list": sorted(c for c in selected if "A" not in effective[c]),
            "shared_owners": sorted(observations.keys() - selected.keys()),
            "observations": observations,
            "unmarked_members": unmarked,
            "issues": report["issues"],
        },
    )
    return int(bool(report["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "original, unedited review_owners.py JSON"),
        ("candidates", "CSV of selected link records"),
        ("work", "offline extract_wave32part06.py output directory"),
        ("out", "new private review directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    old = os.umask(0o077)
    try:
        require(not args.out.exists() and not args.out.is_symlink(), "destination exists")
        with tempfile.TemporaryDirectory(dir=args.out.parent) as temp:
            result = stage(args, Path(temp))
            Path(temp).rename(args.out)
        return result
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error) as exc:
        parser.error(str(exc))
    finally:
        os.umask(old)


if __name__ == "__main__":
    raise SystemExit(main())
