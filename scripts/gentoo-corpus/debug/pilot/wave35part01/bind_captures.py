# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 01 notices to selected private GNU links offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import posixpath
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from pilot.wave33part01.bind_captures import check_inputs, identity, terms, verified
from pilot.wave35part01 import extract
import review_notices
import review_owners
from review_owners import parse, require, sha

# Raw output of extract.prepare, also pinned by test_wave35part01.py.
EXTRACTOR = {
    "owners.json": "e90c114d1e78261fb8269210ccee9854b3fa29c913aacdfdff9ba78569f10c82",
    "members.json": "940319a371695148544ae20a1e50407c285a86f2cc5838302fb4b99b02b93ed7",
}


def selection(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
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
                and name == Path(name).name and Path(name).suffix == ".json"
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid identity")
        records = selected.setdefault(cpv, {})
        require(cid not in ids and digest not in hashes and name not in records,
                f"{label}: duplicate selection")
        records[name] = (cid, digest, output)
        ids.add(cid)
        hashes.add(digest)
    require(selected, "no wave35part01 candidates")
    return selected, outside


def metadata(root, cpv, package, audit, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    installed = verified(root, "records/installed.json", package["installed_sha256"])
    flags = verified(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list), f"{cpv}: invalid installed metadata")
    identity(installed, cpv)
    identity(flags, cpv)
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in installed["packages"])
    current = terms(flags)
    require(current["license"] == audit["license"], f"{cpv}: effective LICENSE mismatch")
    # review_owners.scan replaces a previous installation with the compile
    # environment. Check for conflicts first, without borrowing missing fields.
    if cpv in inventory:
        old = inventory[cpv]
        restrict = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and not old["blocked"] and len(restrict) <= 1,
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    files = sorted(Path(path).name for path in audit["archives"])
    distfiles = installed.get("target_distfiles", [])
    require(isinstance(distfiles, list) and (not distfiles or sorted(distfiles) == files),
            f"{cpv}: installed distfiles mismatch")
    for key, choices in (("A", [files]), ("USE", [sorted(use.split()) for use in audit["use"]])):
        if key in flags:
            require(sorted(flags[key].split()) in choices, f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def check_link(raw, cpv, label, warnings):
    identity(raw, cpv)
    invocation(raw, cpv, label)  # Includes check_capture.classify and the shim's output parser.
    identity(raw.get("env", {}), cpv)
    # An absolute output can hide a probe cwd. Also check normalized spellings.
    full = posixpath.normpath(posixpath.join(raw["cwd"], raw["output"]))
    require(raw.get("role") not in ("probe", "configure-probe")
            and "configure" not in (raw.get("ebuild_phase"), raw.get("EBUILD_PHASE"))
            and full.lstrip("/") != "dev/null" and not check_capture.PROBE.fullmatch(posixpath.basename(full))
            and not any(d in raw["cwd"] + "/" or d in full for d in check_capture.PROBE_DIRS),
            f"{label}: configure probe")
    responses = [item["path"] for item in raw.get("response_files", [])]
    if responses:
        # Never open guest @paths here. The only -o may be in a response.
        args = raw["args"]
        require(responses == [a[1:] for a in args if a.startswith("@") and len(a) > 1],
                f"{label}: response order mismatch")
        require(output_path(["-o", raw["output"], *args]) == raw["output"],
                f"{label}: inconsistent output argument")
        warnings.append(f"{label}: verify response file expansion and output")
    return responses


def links(root, package, rows, installed, inventory, sizes, warnings):
    cpv = installed["target"]
    directory = root / "records/links-bfd"
    # review_notices.coverage hashes siblings too, to catch duplicate records.
    require(directory.resolve(strict=True) == directory and directory.is_dir(), f"{cpv}: unsafe links")
    for path in directory.glob("*.json"):
        regular(directory, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        raw = verified(directory, name, digest)
        responses = check_link(raw, cpv, label, warnings)
        case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("record", name) == name and raw.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(original == dict(case, record=name) and original["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited candidate")
        check_inputs(raw, case, sizes, label, warnings)
        require(any(case["input_owners"][i["path"]] == cpv for i in raw["inputs"]),
                f"{label}: no target-owned input")
        # "approved" selects raw digests in review_notices. Never assign a role.
        selected[digest] = dict(record=name, case_id=cid, output=output, cwd=case["cwd"],
                                output_sha256=raw["output_sha256"], response_files=responses,
                                inputs=case["inputs"], input_owners=case["input_owners"],
                                evidence=case["evidence"])
    return selected


def bind(captures, draft, selected, sources, members):
    packages, owners, inventories, sizes = {}, {}, {}, {}
    recipes, warnings, unknown = [], [], {}
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing ownership draft")
        package = draft["packages"][cpv]
        audit = members[cpv]
        installed, flags, inventory = metadata(root, cpv, package, audit, warnings)
        inventories[cpv] = inventory
        cases = links(root, package, rows, installed, inventory, sizes, warnings)
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        observations = {owner: inventory[owner] for owner in sorted(used)}
        packages[cpv] = dict(approved=cases, observations=observations, archives=audit["archives"],
                             installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        recipes.append(dict(cpv=cpv, effective=flags))
        for owner, info in observations.items():
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner], f"{owner}: edited restrictions")
            row = owner_terms(draft, cpv, owner, info)
            if "restrict" not in row:
                unknown.setdefault(owner, []).append(cpv)
            entry = owners.setdefault(owner, {})
            for key, value in row.items():
                require(entry.setdefault(key, value) == value, f"{owner}: conflicting installed {key}")
        owners[cpv].update(sources[cpv])

    # Check all known values before omitting a restriction missing in even one
    # build. Keep the separate observations in packages for the reviewer.
    for owner in unknown:
        owners[owner].pop("restrict", None)
    shared = sorted(owners.keys() - selected.keys())
    base = []
    for owner in shared:
        flags = {k.upper(): owners[owner][k] for k in ("license", "restrict") if k in owners[owner]}
        base.append(dict(cpv=owner, flags=flags))

    # The checksum covers every installed package in every draft target.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    evidence = dict(review_required=True, snapshot=snapshot, packages=packages, owners=owners,
                    extractor_sha256=EXTRACTOR, source_revision=extract.REV,
                    public_revision=extract.PUBLIC, part=extract.PART)
    gaps = dict(shared_owners=shared, unknown_restrict=unknown, snapshot_checked=complete,
                unselected_targets=sorted(sources.keys() - selected.keys()), source_gaps={})
    for cpv in selected:
        audit = members[cpv]
        gaps["source_gaps"][cpv] = dict(unselected=audit["unselected"],
                                        source_only=sorted(audit["source_only"]),
                                        obligations=audit["obligations"])
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    sources = verified(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = verified(work, "members.json", EXTRACTOR["members.json"])
    candidates = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(candidates)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(candidates))

    # review_notices hashes the staged excerpts and texts. Also verify the
    # supplemental pieces, but never fold them into a target's notice.
    files = work / "sources"
    for cpv in selected:
        for item in [*sources[cpv]["upstream"], *sources[cpv]["texts"].values()]:
            regular(files, item["path"])
        for pieces in members[cpv]["source_only"].values():
            for item in pieces.values():
                regular(files, item["path"])
                review_notices.checked(files, item["path"], item["sha256"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=files, public_part=None, recipes=save("recipes.json", recipes),
            base_recipes=save("base-recipes.json", base), evidence=save("evidence.json", evidence),
            out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        missing = gaps["unknown_restrict"].keys()
        for issue in result["issues"]:
            owner, _, reason = issue.partition(": ")
            require(owner in shared or (owner in missing and reason == "unknown RESTRICT"), issue)
        require(result["review_required"] is True and result["uncovered"].keys() == shared | missing
                and result["owners"].keys() == evidence["owners"].keys()
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        save("gaps.json", dict(result, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for option, help_text in (
        ("captures", "recaptured directory"),
        ("draft", "original review_owners.py draft"),
        ("candidates", "CSV with header " + ",".join(HEADER)),
        ("work", "wave35part01 extract.py output"),
        ("out", "new private directory for evidence, notices and gaps"),
    ):
        parser.add_argument("--" + option, type=Path, required=True, help=help_text)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError, csv.Error) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
