# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind Wave 32 part 01 notice excerpts to selected private links, offline."""

import argparse
import csv
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import review_notices
import review_owners
from review_owners import parse, require, sha

output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]

# Exact extract.py outputs at 5ec038c9d24b9ea6d35df534c988831b621e8c34.
# The first pin also binds every excerpt, license text and exception note.
OWNERS = "3486335384a9a5d1c2820bc68bcbc5f10d27cddffae947679fe7f2038a6f952a"
MEMBERS = "3b52d4870a834f054d32ac27142f48b887c9f53525651a91fb110afc51b03344"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def selection(path, targets):
    selected, ids, hashes = {}, set(), set()
    outside = 0
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        require(next(reader, None) == HEADER, "unexpected candidates header")
        for row in reader:
            label = f"candidates line {reader.line_num}"
            require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
            cpv, cid, digest, record, output = row
            require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
            if cpv not in targets:
                outside += 1
                continue
            require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest),
                    f"{label}: invalid case ID or capture digest")
            require(Path(record).name == record and record.endswith(".json")
                    and record.isprintable() and "\\" not in record,
                    f"{label}: expected a record basename")
            records = selected.setdefault(cpv, {})
            require(record not in records and cid not in ids and digest not in hashes,
                    f"{label}: duplicate selection")
            ids.add(cid)
            hashes.add(digest)
            records[record] = (cid, digest, output)
    require(selected, "no wave32part01 candidates")
    return selected, outside


def metadata(root, cpv, package):
    def read(name, key):
        raw = check_capture.regular(root, name).read_bytes()
        require(sha(raw) == package[key], f"{cpv}: stale {name}")
        return parse(raw)

    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an ownership draft")
    installed = read("records/installed.json", "installed_sha256")
    effective = read("effective.json", "effective_sha256")
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    require(isinstance(installed["input_owners"], dict), f"{cpv}: invalid installed owner map")
    inventory = review_owners.unique(
        (p["cpv"], review_owners.terms(p)) for p in installed["packages"]
    )
    # A clean compile need not install the target. Never replace the compile
    # environment with a previously installed copy.
    current = review_owners.terms(effective)
    require(current["license"], f"{cpv}: missing effective LICENSE")
    require(isinstance(current["restrict"], str), f"{cpv}: missing effective RESTRICT")
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"]
                and old["restrict"] in (None, current["restrict"]),
                f"{cpv}: installed and effective terms differ")
    inventory[cpv] = current
    return installed, effective, inventory


def invocation(record, cpv, label):
    """The case ID normalizes arguments but does not validate their types."""
    args = record["args"]
    env = record.get("env", {})
    require(isinstance(args, list) and args
            and all(isinstance(s, str) and s and "\0" not in s
                    for s in [record["argv0"], record["cwd"], record["output"], *args]),
            f"{label}: invalid linker arguments")
    require(isinstance(env, dict) and all(isinstance(v, str) and "\0" not in v
                                          for v in env.values()), f"{label}: invalid environment")
    reason = check_capture.classify(record, cpv)
    require(reason is None and type(record["output_size"]) is int,
            f"{label}: {reason or 'invalid output size'}")
    # Never expand a response path from the capture on this host.
    responses = {a[1:] for a in args if a.startswith("@") and len(a) > 1}
    require(responses == {item["path"] for item in record.get("response_files", [])},
            f"{label}: inconsistent response files")
    if not responses:
        require(output_path(args) == record["output"], f"{label}: inconsistent output argument")


def links(root, cpv, records, package, installed, inventory):
    directory = root / "records/links-bfd"
    # review_notices.coverage also reads the unselected JSONs to find duplicates.
    require(directory.resolve(strict=True) == directory, f"{cpv}: unsafe links directory")
    for path in directory.glob("*.json"):
        check_capture.regular(directory, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        raw = check_capture.regular(directory, name).read_bytes()
        require(sha(raw) == digest, f"{label}: capture SHA-256 mismatch")
        record = parse(raw)
        invocation(record, cpv, label)
        case = review_owners.candidate(
            record, cpv, installed["input_owners"], inventory, shipped
        )
        require(case["case_id"] == cid == record.get("case_id", cid)
                and case["output"] == output
                and record.get("cp", package["cp"]) == package["cp"],
                f"{label}: link identity mismatch")
        require(package["candidates"].get(digest) == dict(case, record=name),
                f"{label}: stale or edited ownership candidate")
        paths = case["input_owners"]
        inputs = record["inputs"] + record.get("response_files", [])
        require(len(paths) == len(inputs), f"{label}: duplicate input path")
        for item in inputs:
            path = item["path"]
            require(type(item["size"]) is int and "\0" not in path
                    and "\0" not in item.get("real", ""),
                    f"{label}: invalid input {path!r}")
            owner = paths[path]
            require(owner and owner in inventory, f"{label}: unresolved owner for {path!r}")
            require(item.get("owner", owner) == owner, f"{label}: conflicting owner for {path!r}")
        # "approved" is the notice reader's selection key. No role or decision.
        selected[digest] = dict(record=name, case_id=cid, output=output, input_owners=paths,
                                evidence=case["evidence"])
    return selected


def owner_terms(draft, cpv, owner, info):
    row = draft["owners"][owner]
    require(row["observations"][cpv] == info and row["license"] == info["license"]
            and info["license"], f"{cpv}: inconsistent terms for {owner}")
    require(row["notices"] == [] and all(row[key] is False for key in (
        "redistributable", "notices_reviewed", "restrictions_reviewed"
    )), f"{owner}: expected an unreviewed owner")
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['restrict']}")
    terms = {"license": info["license"], "redistributable": False}
    if info["restrict"] is not None:
        require(isinstance(info["restrict"], str), f"{owner}: invalid RESTRICT")
        terms["restrict"] = info["restrict"]
    return terms


def bind(captures, draft, selected, sources, members):
    packages, owners, inventory = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        installed, flags, inventory[cpv] = metadata(root, cpv, package)
        cases = links(root, cpv, records, package, installed, inventory[cpv])
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        require(flags["LICENSE"].strip() == sources[cpv]["license"],
                f"{cpv}: effective LICENSE differs from pinned source")
        for key, expected in (("A", Path(members[cpv]["archive"]).name),
                              ("USE", members[cpv]["use"])):
            if key not in flags:
                warnings.append(f"{cpv}: no captured {key} to compare with source")
            else:
                require(sorted(flags[key].split()) == sorted(expected.split()),
                        f"{cpv}: source {key} mismatch")
        effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
        recipes.append(dict(cpv=cpv, effective=effective))
        used = {cpv}
        for digest, case in cases.items():
            for path, owner in case["input_owners"].items():
                used.add(owner)
                if "possible_generators" in case["evidence"][path]:
                    warnings.append(f"{cpv} {digest}: verify generator {owner} for {path!r}")
        for owner in sorted(used):
            terms = owner_terms(draft, cpv, owner, inventory[cpv][owner])
            if owner == cpv:
                owners[cpv] = {**sources[cpv], **terms}
            else:
                require(owner not in selected, f"{cpv}: cross-target owner {owner}")
                require(owners.setdefault(owner, terms) == terms,
                        f"{owner}: conflicting installed terms")
                base[owner] = {key.upper(): terms[key] for key in ("license", "restrict")
                               if key in terms}

    # review_owners includes every installed package in its checksum, even
    # for unrelated targets whose capture trees may be absent here.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    if selected.keys() == draft["packages"].keys():
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventory], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    evidence = dict(review_required=True, snapshot=snapshot, packages=packages, owners=owners,
                    extractor_sha256={"owners.json": OWNERS, "members.json": MEMBERS})
    installed = [dict(cpv=c, flags=base[c]) for c in sorted(base)]
    return evidence, recipes, installed, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    sources = parse(review_notices.checked(args.work, "owners.json", OWNERS))["owners"]
    members = parse(review_notices.checked(args.work, "members.json", MEMBERS))
    selected, outside = selection(args.candidates, sources)
    draft = parse(args.draft.read_bytes())
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, warnings = bind(captures, draft, selected, sources, members)
    shared = [row["cpv"] for row in base]

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            return path

        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=args.work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared, issue)
        require(result["review_required"] is True and set(result["uncovered"]) == set(shared)
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        result["shared_owners"] = shared
        result["outside_part_rows"] = outside
        save("gaps.json", result)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--captures", type=Path, required=True, help="recaptured directory")
    parser.add_argument("--draft", type=Path, required=True, help="original review_owners.py JSON")
    parser.add_argument("--candidates", type=Path, required=True, help="selected candidates.csv")
    parser.add_argument("--work", type=Path, required=True, help="pinned extract.py output")
    parser.add_argument("--out", type=Path, required=True, help="new private directory")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError,
            csv.Error, RuntimeError) as error:
        parser.error(str(error))
    if status:
        print("Private draft has unresolved shared owners. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
