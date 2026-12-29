"""Bind wave 32 part 09 source notices to private, unreviewed capture candidates."""

import argparse
import csv
import io
import json
import os
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices as notices
import review_owners as owners
from review_owners import require, sha

# Complete extract09.py output at bf8f81e6b8b74d6a13582fa99bf6bea97b52de45.
# This pins both revisions, the target set, archive inventories and every excerpt.
EXTRACT_SHA256 = "749b5273f8958355398b3c6b89cb0e05b7abbaca0e376a8f6085e04b82f7f5da"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, cases, hashes = {}, set(), set()
    for row in rows:
        label = f"candidates row {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, case, digest, record, output = row
        require(notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", case)
            and owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", record, re.ASCII)
            and "\0" not in output,
            f"{label}: invalid identity or record name",
        )
        require(
            case not in cases and digest not in hashes, f"{label}: duplicate selection"
        )
        cases.add(case)
        hashes.add(digest)
        selected.setdefault(cpv, {})[digest] = (case, record, output)
    require(selected, "no wave32part09 candidates")
    return selected


def verified(root, name, digest):
    data = check_capture.regular(root, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {name}")
    return notices.decode(data)


def input_gaps(cpv, digest, raw, case, gaps):
    """Keep capture path spellings and groups, including repeated response files."""
    for group in ("inputs", "response_files"):
        for item in raw.get(group, []):
            path = item["path"]
            owner = case["input_owners"][path]
            proof = case["evidence"][path]
            location = [cpv, digest, group, path]
            if owner is None:
                require(
                    proof["issue"] == "unresolved", f"{cpv} {path}: {proof['issue']}"
                )
                gaps["unresolved"].append(location)
            elif owner != cpv:
                gaps["shared_owners"].setdefault(owner, []).append(location)
                if "possible_generators" in proof:
                    gaps["generator_hints"].append(location)


def observations(cpv, used, draft, fresh, installed):
    """Compare just this target's observations from a possibly mixed draft."""
    observed = {}
    for owner in sorted(used):
        require(
            owner == cpv or owner not in draft["packages"],
            f"{cpv}: cross-target owner {owner}",
        )
        entry = draft["owners"][owner]
        observation = entry["observations"][cpv]
        require(
            notices.CPV.fullmatch(owner)
            and dict(entry, observations={cpv: observation}) == fresh["owners"][owner],
            f"{cpv}: stale owner or terms for {owner}",
        )
        observed[owner] = observation

    # Compile-only targets normally have no VDB entry. Never let the
    # effective.json override in scan() hide a contradictory installed row.
    for row in installed["packages"]:
        if row["cpv"] != cpv:
            continue
        installed_terms = owners.terms(row)
        for field in ("LICENSE", "RESTRICT"):
            if field in row:
                key = field.lower()
                require(
                    installed_terms[key] == observed[cpv][key],
                    f"{cpv}: conflicting {field}",
                )
    return observed


def capture(root, cpv, rows, draft, gaps):
    """Recompute the same owner suggestions and case IDs as the draft producer."""
    folder = root / cpv.replace("/", "__")
    links = folder / "records/links-bfd"
    package = draft["packages"][cpv]
    require(
        package["cp"] == owners.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected draft",
    )
    effective = verified(folder, "effective.json", package["effective_sha256"])
    installed = verified(folder, "records/installed.json", package["installed_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    status = folder / "status"
    if status.exists() or status.is_symlink():
        require(
            check_capture.regular(folder, "status").read_text().strip() == "0",
            f"{cpv}: failed build",
        )
    else:
        gaps["issues"].append(f"{cpv}: no build status")

    # scan() and review_notices read the whole links-bfd directory. Check its
    # paths first, including unselected probes and copies of selected records.
    require(
        links.resolve(strict=True) == links and links.is_dir(),
        f"{cpv}: unsafe links-bfd",
    )
    for path in links.glob("*.json"):
        check_capture.regular(links, path.name)
    fresh, inventory = owners.scan(root, [cpv])
    current = fresh["packages"][cpv]
    for key in ("installed_sha256", "effective_sha256"):
        require(current[key] == package[key], f"{cpv}: changed {key}")

    records, lookup = {}, {}
    used = {cpv}
    for digest, (case, name, output) in sorted(rows.items()):
        raw = verified(links, name, digest)
        reason = check_capture.classify(raw, cpv)
        require(not reason, f"{cpv} {name}: {reason}")
        actual = current["candidates"].get(digest)
        require(
            actual
            and actual == package["candidates"].get(digest)
            and (actual["case_id"], actual["record"], actual["output"])
            == (case, name, output)
            and raw.get("case_id", case) == case,
            f"{cpv} {name}: stale candidate or identity mismatch",
        )
        mapping = actual["input_owners"]
        input_gaps(cpv, digest, raw, actual, gaps)
        used.update(owner for owner in mapping.values() if owner is not None)
        # review_notices.coverage calls this lookup "approved". Omit role
        # and all attestations. Store the private identity and proof apart.
        lookup[digest] = {"input_owners": mapping}
        records[digest] = {
            k: actual[k]
            for k in ("case_id", "record", "output", "cwd", "inputs", "evidence")
        }
        records[digest]["output_sha256"] = raw["output_sha256"]
        records[digest]["response_files"] = [
            i["path"] for i in raw.get("response_files", [])
        ]

    result = {
        "installed_sha256": package["installed_sha256"],
        "effective_sha256": package["effective_sha256"],
        "observations": observations(cpv, used, draft, fresh, installed),
        "records": records,
        "approved": lookup,
    }
    return result, effective, inventory[cpv]


def notice_owners(terms, selected, source, gaps):
    entries, base = {}, []
    for owner, info in sorted(terms.items()):
        expression, restriction = info["license"], info["restrict"]
        flags = {}
        if expression:
            flags["LICENSE"] = expression
        else:
            gaps["issues"].append(f"{owner}: missing installed LICENSE")
        if restriction is None:
            gaps["issues"].append(f"{owner}: unknown RESTRICT")
        else:
            require(isinstance(restriction, str), f"{owner}: invalid RESTRICT")
            flags["RESTRICT"] = restriction
            if info["blocked"]:
                gaps["issues"].append(f"{owner}: blocked RESTRICT {restriction}")
        entry = {key.lower(): value for key, value in flags.items()}
        if owner in selected:
            entry.update(source["owners"][owner])
        else:
            gaps["issues"].append(
                f"{owner}: shared owner needs separate notice evidence"
            )
            base.append({"cpv": owner, "flags": flags})
        entries[owner] = dict(entry, redistributable=False)
    return entries, base


def collect(root, selected, draft, source):
    packages, recipes, terms = {}, [], {}
    gaps = {
        "review_required": True,
        "issues": [],
        "shared_owners": {},
        "unresolved": [],
        "generator_hints": [],
        "source_review": {},
    }
    inventory = {}
    for cpv in sorted(selected):
        package, flags, installed = capture(root, cpv, selected[cpv], draft, gaps)
        inventory[cpv] = installed
        packages[cpv] = package
        recipes.append({"cpv": cpv, "effective": flags})
        for owner, info in package["observations"].items():
            require(
                terms.setdefault(owner, info) == info,
                f"{owner}: conflicting installed terms",
            )

        recipe = source["owners"][cpv]
        require(
            recipe["license"] == terms[cpv]["license"],
            f"{cpv}: effective LICENSE mismatch",
        )
        archive = source["archives"][cpv]
        if "A" in flags:
            require(
                flags["A"].split() == [Path(archive["path"]).name],
                f"{cpv}: archive mismatch",
            )
        else:
            gaps["issues"].append(f"{cpv}: missing compile archive list A")
        gaps["source_review"][cpv] = {
            "exceptions": recipe["exceptions"],
            "member_gaps": Counter(
                gap for member in archive["members"].values() for gap in member["gaps"]
            ),
        }

    # A batch snapshot also covers the inventory of unrelated packages.
    # Never read other parts' captures to manufacture a subset snapshot.
    require(owners.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    if selected.keys() == draft["packages"].keys():
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        digest = sha(json.dumps([body, inventory], sort_keys=True).encode())
        require(draft["snapshot"] == digest, "ownership draft snapshot mismatch")
    else:
        gaps["issues"].append("Mixed draft: whole-batch snapshot not checked")

    entries, base = notice_owners(terms, selected, source, gaps)
    evidence = {k: source[k] for k in ("source_revision", "public_revision", "part")}
    evidence.update(
        review_required=True,
        source_evidence_sha256=EXTRACT_SHA256,
        packages=packages,
        owners=entries,
        archives={cpv: source["archives"][cpv] for cpv in packages},
    )
    return evidence, recipes, base, gaps


def bind(args):
    root = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    out = args.out
    require(not out.exists() and not out.is_symlink(), "destination exists")
    require(
        not any(out.resolve().is_relative_to(p) for p in (work, root)),
        "output inside inputs",
    )
    source = verified(work, "evidence.json", EXTRACT_SHA256)
    data = args.candidates.read_bytes()
    selected = selection(data, source["owners"])
    raw = args.draft.read_bytes()
    evidence, recipes, base, gaps = collect(root, selected, notices.decode(raw), source)
    evidence.update(draft_sha256=sha(raw), candidates_sha256=sha(data))

    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp)
        for cpv in selected:
            entry = evidence["owners"][cpv]
            for item in [*entry["upstream"], *entry["texts"].values()]:
                name = item["path"]
                check_capture.regular(work / "sources", name)
                text = notices.checked(work / "sources", name, item["sha256"])
                dest = stage / "sources" / name
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(text)
        for name, contents in (
            ("evidence", evidence),
            ("recipes", recipes),
            ("base-recipes", base),
            ("gaps", gaps),
        ):
            (stage / f"{name}.json").write_text(
                json.dumps(contents, indent=2, sort_keys=True, allow_nan=False) + "\n"
            )
        stage.rename(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "unedited review_owners.py draft JSON"),
        ("candidates", "CSV with header " + ",".join(HEADER)),
        ("work", "verified extract09.py output containing evidence.json and sources/"),
        ("out", "new private directory for review_notices.py inputs"),
    ):
        parser.add_argument("--" + key, type=Path, required=True, help=help_text)
    args = parser.parse_args()
    try:
        bind(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    main()
