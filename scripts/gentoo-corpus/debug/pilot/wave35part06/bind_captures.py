# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 06 notices to selected private GNU link captures offline."""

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
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, owner_terms
from pilot.wave33part01.bind_captures import check_inputs
from pilot.wave33part02.bind_captures import check_link, checked, identity, notice_owners, terms
from pilot.wave35part06 import extract
import review_notices
import review_owners
from review_owners import parse, require, sha

# Byte-for-byte outputs of this directory's extract.py, including the hashes
# of the individual notice files and both crwx-ng source configurations.
EXTRACTOR = {
    "owners.json": "0a146861e4194b47361225ad5966ff72f353e0ac464ef1f497cb9aafb0e3c370",
    "members.json": "a56e27d5f069fb3645fb703c0166c1048813b5e26c4b4a9b449b21e6ea3edb76",
}


def selection(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    outside = 0
    for row in rows:
        label = f"candidates line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in extract.TARGETS:
            outside += 1
            continue
        require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
                and Path(name).name == name and Path(name).suffix == ".json"
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid case ID, capture digest, record basename or output")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in digests,
                f"{label}: duplicate selection")
        records[name] = (cid, digest, output)
        ids.add(cid)
        digests.add(digest)
    require(selected, "no wave35part06 candidates")
    return selected, outside


def metadata(root, cpv, package, source, audit, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    inst = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(inst["target"] == cpv and isinstance(inst["packages"], list)
            and isinstance(inst["input_owners"], dict) and isinstance(inst.get("target_elf", []), list),
            f"{cpv}: wrong installed target or invalid inventory")
    identity(cpv, inst)
    identity(cpv, flags)
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in inst["packages"])
    # clean compile may leave an old VDB entry or none at all. Keep the
    # compile observation intact even when only the old entry has RESTRICT.
    previous = inventory.get(cpv)
    if previous is not None:
        restrictions = {previous["restrict"], current["restrict"]} - {None}
        require(previous["license"] == current["license"] and not previous["blocked"]
                and len(restrictions) <= 1, f"{cpv}: conflicting installed target terms")
    inventory[cpv] = current

    archive = Path(audit["archive"]).name
    if os.path.lexists(root / "archives"):
        lines = regular(root, "archives").read_text(encoding="utf-8").splitlines()
        require(lines and all(line.split() == [archive] for line in lines),
                f"{cpv}: conflicting compile archives")
    # collect.py can return [] when it could not determine the files.
    require(inst.get("target_distfiles", []) in ([], [archive]),
            f"{cpv}: conflicting target distfiles")
    # audit["use"] is only a default. Compare against every indexed row.
    for key, choices in (("A", [archive]), ("USE", audit["uses"])):
        if key in flags:
            require(isinstance(flags[key], str)
                    and sorted(flags[key].split()) in [sorted(v.split()) for v in choices],
                    f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return inst, effective, inventory, previous


def links(root, package, records, inst, inventory, sizes, warnings):
    cpv = inst["target"]
    folder = root / "records/links-bfd"
    # review_notices.coverage hashes siblings as well to detect duplicate captures.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links-bfd")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        # check_link uses check_capture.classify and the capture shim's output
        # parser. It checks direct @paths in order without opening guest files.
        responses = check_link(raw, cpv, label, warnings)
        identity(cpv, raw.get("env", {}))
        require(raw.get("role") != "probe" and raw.get("EBUILD_PHASE") != "configure",
                f"{label}: configure probe")
        require(re.fullmatch(r"(?:[\w.+-]+-)?ld(?:\.bfd)?", Path(raw["argv0"]).name),
                f"{label}: expected GNU ld")
        case = review_owners.candidate(raw, cpv, inst["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("record", name) == name and raw.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == dict(case, record=name)
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")
        check_inputs(raw, case, sizes, label, warnings)
        # 'approved' below selects raw records for review_notices. Do not
        # carry over a suggested role or confer any review decisions.
        selected[digest] = {
            "record": name, "case_id": cid, "cwd": case["cwd"], "output": output,
            "output_sha256": raw["output_sha256"], "inputs": case["inputs"],
            "input_owners": case["input_owners"], "response_files": responses,
            "evidence": case["evidence"],
        }
    return selected


def bind(captures, draft, selected, sources, members):
    packages, inventories, observations, sizes = {}, {}, {}, {}
    recipes, warnings = [], []
    require(selected.keys() <= draft["packages"].keys(), "selected target missing from draft")
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package, audit = draft["packages"][cpv], members[cpv]
        inst, effective, inventory, previous = metadata(
            root, cpv, package, sources[cpv], audit, warnings
        )
        inventories[cpv] = inventory
        cases = links(root, package, records, inst, inventory, sizes, warnings)
        used = {cpv}
        for case in cases.values():
            used.update(case["input_owners"].values())
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: expected unedited restrictions")
            row = owner_terms(draft, cpv, owner, inventory[owner])
            observations.setdefault(owner, {})[cpv] = row
        packages[cpv] = {
            "approved": cases, "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"], "installed_target": previous,
            "observations": {owner: inventory[owner] for owner in used},
            "archive": dict(file=audit["archive"], sha256=audit["sha256"], size=audit["size"]),
        }
        recipes.append(dict(cpv=cpv, effective=effective))

    # The snapshot covers even unused VDB rows in other targets, whose
    # private files may be unavailable when binding one part of a batch.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    owners, base, unknown = notice_owners(observations, selected, sources)
    evidence = dict(
        review_required=True, packages=packages, owners=owners, snapshot=snapshot,
        extractor_sha256=EXTRACTOR, source_revision=extract.REV, public_revision=extract.PUBLIC,
        part=extract.PART,
    )
    gaps = dict(
        shared_owners=[r["cpv"] for r in base], unknown_restrict=unknown,
        snapshot_checked=complete, unselected_targets=sorted(sources.keys() - selected.keys()),
        unselected_code={c: members[c]["unselected"] for c in selected},
    )
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    captures = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    sources = checked(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = checked(work, "members.json", EXTRACTOR["members.json"])
    require(sources.keys() == members.keys() == extract.TARGETS.keys(), "unexpected extraction")
    for audit in members.values():
        require((audit["revision"], audit["sums"], audit["public"], audit["part"], audit["part_sum"])
                == (extract.REV, extract.SUMS, extract.PUBLIC, extract.PART, extract.PART_SUM),
                "unexpected source or pilot revision")
    csv_data = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(csv_data)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))
    for cpv in selected:
        owner = sources[cpv]
        for ref in [*owner["upstream"], *owner["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The reviewer checks every selected attachment against owners.json.
        # Its optional public_part pins an earlier, different pilot.
        report = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = set(gaps["unknown_restrict"])
        missing = {f"{c}: unknown RESTRICT" for c in unknown}
        for issue in report["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(report["review_required"] is True and missing <= set(report["issues"])
                and report["uncovered"].keys() == shared | unknown
                and report["owners"].keys() == evidence["owners"].keys()
                and all(o["redistributable"] is False for o in report["owners"].values()),
                "unexpected notice review result")
        report["warnings"].extend(warnings)
        save("gaps.json", dict(report, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(report["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for option, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "unedited review_owners.py draft JSON"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "offline wave35part06 extract.py output directory"),
        ("out", "new private directory for evidence, staged notices and gaps"),
    ):
        parser.add_argument("--" + option, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
