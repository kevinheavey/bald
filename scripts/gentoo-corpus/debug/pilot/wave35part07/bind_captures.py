# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 07 notices to selected local GNU links for private review."""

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
import review_notices
import review_owners
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, owner_terms
from pilot.wave33part01.bind_captures import check_inputs
from pilot.wave33part02.bind_captures import check_link, checked, identity, notice_owners, terms
from pilot.wave35part07 import extract
from review_owners import parse, require, sha

# Byte-for-byte output of this directory's extract.py. These pin both public
# revisions, all configurations, archives, review queues and notice references.
EXTRACTOR = {
    "owners.json": "45f9e2e56049ef0a13ec41284f4c9118575f009cefac1bfc8da61b1a15b51d54",
    "members.json": "8412ff6fecf812956d8f2682346985b303702b32304e8d52af681f084b70b865",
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
                f"{label}: invalid candidate identity")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in digests,
                f"{label}: duplicate selection")
        records[name] = (cid, digest, output)
        ids.add(cid)
        digests.add(digest)
    require(selected, "no wave35part07 candidates")
    return selected, outside


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    installed = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list), f"{cpv}: invalid installed metadata")
    identity(cpv, installed)
    identity(cpv, flags)
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in installed["packages"])
    # review_owners.scan uses the compile environment for the target. Check
    # an older installed copy separately before replacing it in the inventory.
    if cpv in inventory:
        old = inventory[cpv]
        known = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and not old["blocked"] and len(known) <= 1,
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    # extract.py verifies that every configuration uses the entire archive
    # set for its CPV, including the separate Gentoo Ice skin for Audacious.
    for key in ("A", "USE"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
        else:
            require(isinstance(flags[key], str), f"{cpv}: invalid {key}")
    if "A" in flags:
        names = sorted(Path(name).name for name in source["archives"])
        require(sorted(flags["A"].split()) == names, f"{cpv}: source A mismatch")
    configs = source["configurations"]
    if "USE" in flags:
        use = sorted(flags["USE"].split())
        configs = [row for row in configs if sorted(row["use"].split()) == use]
        require(configs, f"{cpv}: source USE mismatch")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, inventory, effective, configs


def links(root, package, rows, installed, inventory, sizes, warnings):
    cpv = installed["target"]
    folder = root / "records/links-bfd"
    # review_notices.coverage reads siblings too, to detect duplicate raw captures.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links-bfd")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        # Includes check_capture.classify, the shim's output parser and ordered
        # response paths. Never expand a guest @file on the review machine.
        responses = check_link(raw, cpv, label, warnings)
        identity(cpv, raw.get("env", {}))
        require(raw.get("role") != "probe" and raw.get("EBUILD_PHASE") != "configure",
                f"{label}: configure probe")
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
        # 'approved' is the notice reader's lookup key. Do not copy roles or decisions.
        selected[digest] = dict(record=name, case_id=cid, output=output, cwd=case["cwd"],
                                output_sha256=raw["output_sha256"], response_files=responses,
                                inputs=case["inputs"], input_owners=case["input_owners"],
                                evidence=case["evidence"])
    return selected


def bind(captures, draft, selected, owners, members):
    packages, inventories, observations, sizes = {}, {}, {}, {}
    recipes, warnings, source_gaps = [], [], {}
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        source = members[cpv]
        installed, inventory, flags, configs = metadata(root, cpv, package, source, warnings)
        inventories[cpv] = inventory
        cases = links(root, package, rows, installed, inventory, sizes, warnings)
        used = {o for case in cases.values() for o in case["input_owners"].values()}
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            original = draft["owners"].get(owner, {})
            require(cpv in original.get("observations", {}) and "missing_restrict" not in original,
                    f"{cpv}: missing or edited owner observation for {owner}")
            row = owner_terms(draft, cpv, owner, inventory[owner])
            observations.setdefault(owner, {})[cpv] = row

        packages[cpv] = {
            "approved": cases,
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "observations": {o: inventory[o] for o in used},
            "configurations": configs,
            "archives": {name: {k: a[k] for k in ("sha256", "size", "url")}
                         for name, a in source["archives"].items()},
        }
        recipes.append(dict(cpv=cpv, effective=flags))
        source_gaps[cpv] = {
            name: {k: a[k] for k in ("unselected", "no_terms", "no_credit")}
            for name, a in source["archives"].items()
        }

    # The checksum includes installed inventories even for other parts, whose
    # capture directories need not be available for a mixed batch.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(extract.pin([original, inventories]) == snapshot, "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    # One missing observation keeps RESTRICT unknown even if another build
    # observed an explicit empty string. Shared owners need separate notices.
    entries, base, unknown = notice_owners(observations, selected, owners)
    pins = members[next(iter(selected))]["pins"]
    evidence = dict(review_required=True, snapshot=snapshot, packages=packages, owners=entries,
                    extractor_sha256=EXTRACTOR, **pins)
    gaps = dict(shared_owners=[row["cpv"] for row in base], unknown_restrict=unknown,
                snapshot_checked=complete, source_gaps=source_gaps,
                unselected_targets=sorted(owners.keys() - selected.keys()))
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    captures = args.captures.resolve(strict=True)
    owners = checked(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = checked(work, "members.json", EXTRACTOR["members.json"])
    candidates = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(candidates)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, owners, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(candidates))
    for cpv in selected:
        owner = owners[cpv]
        for ref in [*owner["upstream"], *owner["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The reviewer verifies every selected excerpt and generic text. Its
        # optional --public-part targets a different manifest.
        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        missing = {f"{o}: unknown RESTRICT" for o in gaps["unknown_restrict"]}
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(result["review_required"] is True
                and result["uncovered"].keys() == shared | gaps["unknown_restrict"].keys()
                and result["owners"].keys() == evidence["owners"].keys()
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        save("gaps.json", dict(result, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for flag, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "unedited review_owners.py draft JSON"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "offline wave35part07 extract.py output"),
        ("out", "new private output directory"),
    ):
        parser.add_argument("--" + flag, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError, csv.Error) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
