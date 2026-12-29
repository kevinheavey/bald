"""Bind wave 32 part 11 source notices to a private selection of GNU captures."""

import argparse
import csv
import importlib.util
import io
import json
import os
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

import review_notices
import review_owners as ownership
from check_capture import classify, regular, require

COLUMNS = ["cpv", "case_id", "capture_sha256", "record", "output"]
# Gentoo32Attribution11, 953a2ed6aaa78125d81dc4d9376e4a3a53f0e0ae.
EXTRACTOR = "extract_wave32part11.py"
PINS = {
    EXTRACTOR: "b493878c19f76a4249c2caad884ee54f549d951423f66aa8bd81076c829f6d47",
    "targets.json": "549a062261b03a9ceaa7d15e89e9f99ec80c643d54133c833cc60f8549f24f15",
}


def recipe():
    # Each invocation can narrow TARGETS without changing another caller's module.
    for name, pin in PINS.items():
        require(
            ownership.sha(regular(HERE, name).read_bytes()) == pin, f"changed {name}"
        )
    spec = importlib.util.spec_from_file_location("wave32part11", HERE / EXTRACTOR)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(rows, None) == COLUMNS, "expected " + ",".join(COLUMNS))
    selected, digests, ids = {}, set(), set()
    ignored = 0
    for fields in rows:
        require(len(fields) == len(COLUMNS), f"bad candidate at line {rows.line_num}")
        cpv, case, digest, record, output = fields
        ownership.cp(cpv)
        if cpv not in targets:
            ignored += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", case)
            and ownership.SHA.fullmatch(digest)
            and Path(record).name == record
            and record.endswith(".json")
            and "\\" not in record
            and record.isprintable()
            and output
            and "\0" not in output,
            f"{cpv}: invalid candidate at line {rows.line_num}",
        )
        require(
            case not in ids and digest not in digests, f"duplicate selection {case}"
        )
        digests.add(digest)
        ids.add(case)
        selected.setdefault(cpv, []).append(dict(zip(COLUMNS, fields, strict=True)))
    require(selected, "no selected wave32part11 captures")
    return selected, ignored


def metadata(root, cpv, package, target):
    def read(name, key):
        raw = regular(root, name).read_bytes()
        require(ownership.sha(raw) == package[key], f"{cpv}: changed {name}")
        return ownership.parse(raw)

    require(
        package["cp"] == ownership.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected an unedited ownership draft",
    )
    if os.path.lexists(root / "status"):
        require(
            regular(root, "status").read_text().strip() == "0", f"{cpv}: failed build"
        )
    installed = read("records/installed.json", "installed_sha256")
    flags = read("effective.json", "effective_sha256")
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    require(
        flags["LICENSE"].strip() == target["license"],
        f"{cpv}: effective LICENSE mismatch",
    )
    require(
        isinstance(flags.get("RESTRICT"), str), f"{cpv}: missing effective RESTRICT"
    )
    if "A" in flags:
        require(
            flags["A"].split() == [Path(target["archive"]).name],
            f"{cpv}: archive mismatch",
        )
    packages = ownership.unique((p["cpv"], p) for p in installed["packages"])
    if cpv in packages:
        require(
            ownership.terms(packages[cpv]) == ownership.terms(flags),
            f"{cpv}: installed and effective terms differ",
        )
    packages[cpv] = flags
    # review_notices reads every JSON file here when looking up raw digests.
    for link in (root / "records/links-bfd").glob("*.json"):
        regular(root, link.relative_to(root))
    return installed, packages


def check_owner(draft, owner, cpv, inventory):
    require(
        owner in inventory and review_notices.CPV.fullmatch(owner),
        f"{cpv}: unknown owner {owner!r}",
    )
    require(owner in draft["owners"], f"{cpv}: missing draft owner {owner}")
    info = draft["owners"][owner]
    terms = ownership.terms(inventory[owner])
    require(
        terms["license"]
        and info["license"] == terms["license"]
        and info["observations"][cpv] == terms
        and info["notices"] == []
        and all(
            info[key] is False
            for key in ("notices_reviewed", "restrictions_reviewed", "redistributable")
        ),
        f"{cpv}: inconsistent owner draft for {owner}",
    )
    require(not terms["blocked"], f"{owner}: blocked RESTRICT {terms['blocked']}")
    require(
        terms["restrict"] is None or isinstance(terms["restrict"], str),
        f"{owner}: invalid RESTRICT",
    )
    return terms


def check_record(root, row, package, installed, inventory):
    cpv, digest, name = row["cpv"], row["capture_sha256"], row["record"]
    raw = regular(root, "records/links-bfd/" + name).read_bytes()
    require(ownership.sha(raw) == digest, f"{cpv}: capture SHA-256 mismatch for {name}")
    require(
        digest in package["candidates"], f"{cpv}: {name} absent from draft candidates"
    )
    record = ownership.parse(raw)
    reason = classify(record, cpv)
    require(not reason, f"{cpv}: {name}: {reason}")
    args = record["args"]
    require(
        isinstance(record["argv0"], str)
        and record["argv0"]
        and isinstance(args, list)
        and all(isinstance(arg, str) for arg in args)
        and type(record["output_size"]) is int,
        f"{cpv}: invalid invocation in {name}",
    )
    responses = record.get("response_files", [])
    require(
        {arg[1:] for arg in args if arg.startswith("@") and len(arg) > 1}
        <= {item["path"] for item in responses},
        f"{cpv}: missing response file in {name}",
    )
    shipped = {
        e["output_build_id"]
        for e in installed.get("target_elf", [])
        if e.get("output_build_id")
    }
    case = ownership.candidate(
        record, cpv, installed["input_owners"], inventory, shipped
    )
    require(
        case["case_id"] == row["case_id"] == record.get("case_id", row["case_id"])
        and case["output"] == row["output"]
        and package["candidates"][digest] == dict(case, record=name),
        f"{cpv}: record identity or ownership mismatch for {name}",
    )
    for item in record["inputs"] + responses:
        path = item["path"]
        owner = case["input_owners"][path]
        require(owner, f"{cpv}: unresolved owner in {name} for {path!r}")
        require(
            item.get("owner", owner) == owner
            and type(item["size"]) is int
            and "\0" not in path,
            f"{cpv}: inconsistent input in {name} for {path!r}",
        )
    return case


def bind(captures, draft, selected, targets):
    packages, terms, hints, effective = {}, {}, [], {}
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing draft package")
        package = draft["packages"][cpv]
        installed, inventory = metadata(root, cpv, package, targets[cpv])
        effective[cpv] = {
            k: v
            for k, v in inventory[cpv].items()
            if k in ("A", "LICENSE", "RESTRICT", "USE")
        }
        records = {}
        used = {cpv}
        for row in rows:
            case = check_record(root, row, package, installed, inventory)
            digest = row["capture_sha256"]
            records[digest] = {"input_owners": case["input_owners"]}
            used.update(case["input_owners"].values())
            for path, proof in case["evidence"].items():
                if "possible_generators" in proof:
                    hints.append([cpv, digest, path, proof["possible_generators"]])
        # This is review_notices' selection key. No role or attestation is supplied.
        packages[cpv] = {"approved": records}
        for owner in sorted(used):
            require(
                owner == cpv or owner not in selected, f"cross-target owner {owner}"
            )
            observed = check_owner(draft, owner, cpv, inventory)
            require(
                terms.setdefault(owner, observed) == observed,
                f"conflicting terms for {owner}",
            )
    return packages, terms, hints, effective


def save(root, name, data):
    path = root / name
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return path


def notice_recipes(owners, terms, effective):
    """Join captured target flags and installed terms to the extractor output."""
    targets = []
    for cpv, flags in effective.items():
        info = owners[cpv]
        require(
            info["license"] == terms[cpv]["license"], f"{cpv}: source LICENSE mismatch"
        )
        info["restrict"] = flags["RESTRICT"]
        targets.append({"cpv": cpv, "effective": flags})

    # Installed terms are evidence. They cannot supply upstream notices.
    shared = terms.keys() - effective.keys()
    base = []
    for cpv in sorted(shared):
        observed = terms[cpv]
        flags = {"LICENSE": observed["license"]}
        info = {"license": observed["license"]}
        if observed["restrict"] is not None:
            info["restrict"] = flags["RESTRICT"] = observed["restrict"]
        owners[cpv] = info
        base.append({"cpv": cpv, "flags": flags})
    return targets, base, shared


def check_review(report, selected, shared):
    require(
        report["review_required"] is True
        and report["owners"].keys() == (selected | shared)
        and all(
            owner["redistributable"] is False for owner in report["owners"].values()
        ),
        "expected a private notice draft for exactly the observed owners",
    )
    for issue in report["issues"]:
        owner, _, detail = issue.partition(": ")
        require(
            owner in shared
            or (owner in selected and detail == "missing upstream attribution"),
            issue,
        )


def stage(args, out):
    source = recipe()
    raw_csv, raw_draft = args.candidates.read_bytes(), args.draft.read_bytes()
    selected, ignored = selection(raw_csv, source.TARGETS)
    draft = ownership.parse(raw_draft)
    captures = args.captures.resolve(strict=True)
    packages, terms, hints, effective = bind(captures, draft, selected, source.TARGETS)

    source.TARGETS = {c: source.TARGETS[c] for c in sorted(selected)}
    extracted = out / "extract"
    evidence = source.prepare(extracted, args.work)
    members = ownership.parse((extracted / "members.json").read_bytes())
    require(
        evidence["owners"].keys() == members.keys() == selected.keys(),
        "source coverage mismatch",
    )
    evidence.update(packages=packages, review_required=True)
    targets, base, shared = notice_recipes(evidence["owners"], terms, effective)
    report = review_notices.review(
        argparse.Namespace(
            captures=captures,
            sources=extracted / "sources",
            public_part=None,
            recipes=save(out, "recipes.json", targets),
            base_recipes=save(out, "base-recipes.json", base),
            evidence=save(out, "notice-evidence.json", evidence),
            out=out / "notice-stage",
        )
    )
    check_review(report, selected.keys(), shared)
    save(out, "notice-draft.json", report)
    save(
        out,
        "gaps.json",
        {
            "review_required": True,
            "draft_sha256": ownership.sha(raw_draft),
            "candidates_sha256": ownership.sha(raw_csv),
            "ignored_rows": ignored,
            "selected": selected,
            "possible_generators": hints,
            "shared_owners": {
                c: dict(terms[c], paths=report["uncovered"][c]) for c in shared
            },
            "issues": report["issues"],
            "sources_revision": source.REV,
            "source_review": {
                c: {
                    "installed_sha256": draft["packages"][c]["installed_sha256"],
                    "effective_sha256": draft["packages"][c]["effective_sha256"],
                    "archive": source.TARGETS[c]["archive"],
                    "archive_sha256": source.TARGETS[c]["sha256"],
                    "members_sha256": source.TARGETS[c]["members_sha256"],
                    "archive_list_missing": "A" not in effective[c],
                    "exceptions": source.TARGETS[c]["exceptions"],
                    "missing_markers": {
                        n: r["gaps"] for n, r in rows.items() if r.get("gaps")
                    },
                }
                for c, rows in members.items()
            },
        },
    )
    return {
        "review_required": True,
        "targets": len(targets),
        "records": sum(map(len, selected.values())),
        "ignored_rows": ignored,
        "shared_owners": len(shared),
        "issues": len(report["issues"]),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag, help_text in {
        "captures": "recaptured directory",
        "draft": "unedited review_owners.py JSON",
        "candidates": "CSV of selected records",
        "work": "offline source mirror for extract_wave32part11.py",
        "out": "new private directory in an existing parent",
    }.items():
        parser.add_argument("--" + flag, required=True, type=Path, help=help_text)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        require(not os.path.lexists(args.out), "output already exists")
        with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
            root = Path(tmp) / "private"
            root.mkdir()
            result = stage(args, root)
            require(not os.path.lexists(args.out), "output already exists")
            root.rename(args.out)
    except (
        OSError,
        ValueError,
        csv.Error,
        KeyError,
        TypeError,
        AttributeError,
    ) as error:
        parser.error(str(error))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
