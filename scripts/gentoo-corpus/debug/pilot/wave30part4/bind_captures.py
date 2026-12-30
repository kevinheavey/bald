# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 4 notices to unreviewed private capture candidates offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices
import review_owners
from pilot.wave30part4 import extract_wave30part4 as extract
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from review_owners import parse, require, sha

# Exact outputs pinned by test_wave30part4.py, including paths, excerpts and exceptions.
PINS = {
    "owners.json": "89228462c0cb20de0a50a5c4e2e2f939f521a0adfdb034b17b6f70419e017102",
    "provenance.json": "6d5fa4c57685b12349685073187535d7b9e7ba3a1bda01a6e2378e3c4d5466b2",
}
TARGETS = {row["cpv"]: row for row in extract.TARGETS}


class Candidate(NamedTuple):
    case_id: str
    digest: str
    record: str
    output: str


def selection(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    chosen, cases, digests = {}, set(), set()
    outside = 0
    for row in rows:
        label = f"candidates line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in TARGETS:
            outside += 1
            continue
        require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest),
                f"{label}: invalid case ID or capture SHA-256")
        require(name.endswith(".json") and name.isprintable() and Path(name).name == name
                and "\\" not in name and "\0" not in output, f"{label}: invalid record or output")
        records = chosen.setdefault(cpv, {})
        require(name not in records and cid not in cases and digest not in digests,
                f"{label}: duplicate selection")
        records[name] = Candidate(cid, digest, name, output)
        cases.add(cid)
        digests.add(digest)
    require(chosen, "no wave30part4 candidates")
    return chosen, outside


def verified(root, name, expected):
    data = check_capture.regular(root, name).read_bytes()
    require(sha(data) == expected, f"SHA-256 mismatch: {name}")
    return parse(data)


def terms(row):
    if "RESTRICT" in row:
        value = row["RESTRICT"]
        require(isinstance(value, str) and (not value or value.strip()) and "\0" not in value,
                "invalid RESTRICT")
    return review_owners.terms(row)


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unreviewed ownership draft")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    installed = verified(root, "records/installed.json", package["installed_sha256"])
    flags = verified(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list),
            f"{cpv}: invalid installed target or inventory")
    category, pf = cpv.split("/")
    identity = dict(cpv=cpv, CPV=cpv, CATEGORY=category, PF=pf, cp=package["cp"], target=cpv)
    require(all(flags.get(k, v) == v for k, v in identity.items()),
            f"{cpv}: effective target mismatch")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    require(all(isinstance(v, str) and "\0" not in v for v in effective.values()),
            f"{cpv}: invalid effective flags")
    current = terms(effective)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    if "A" in effective:
        require(effective["A"].split() == [Path(TARGETS[cpv]["file"]).name],
                f"{cpv}: effective A differs from pinned distfile")
    for key in ("A", "USE"):
        if key not in effective:
            warnings.append(f"{cpv}: no captured {key}")

    # A compile need not install the target. Compare a previous VDB entry
    # before applying scan()'s override. Never use it to fill missing flags.
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in installed["packages"])
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current
    return installed, effective, inventory


def link(directory, row, package, installed, inventory, shipped):
    cpv = installed["target"]
    cid, digest, name, output = row
    label = f"{cpv} {name}"
    raw = verified(directory, name, digest)
    # Reuse part 01's GNU link, Portage identity, probe and argument checks.
    invocation(raw, cpv, label)
    require(raw.get("cp", package["cp"]) == package["cp"]
            and raw.get("case_id", cid) == cid and raw.get("record", name) == name
            and raw["output"] == output, f"{label}: link identity mismatch")
    require(re.fullmatch(r"(?:[\w.+-]+-)?ld(?:\.bfd)?", Path(raw["argv0"]).name)
            and raw.get("attempt", "bfd") == "bfd", f"{label}: inconsistent GNU linker")
    full = os.path.normpath(os.path.join(raw["cwd"], output))
    require(raw.get("role") not in ("probe", "configure-probe")
            and raw.get("ebuild_phase") != "configure" and full != "/dev/null"
            and not check_capture.PROBE.fullmatch(os.path.basename(full))
            and not any(d in raw["cwd"] + "/" or d in full for d in check_capture.PROBE_DIRS),
            f"{label}: configure probe")
    responses = [s[1:] for s in raw["args"] if s.startswith("@") and len(s) > 1]
    require(responses == [r["path"] for r in raw.get("response_files", [])],
            f"{label}: response file order or count mismatch")
    # An @file can supply -o. Never open a captured operand on this host.
    if responses:
        require(output_path(["-o", output, *raw["args"]]) == output,
                f"{label}: conflicting explicit output")

    case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
    case["record"] = name
    original = package["candidates"].get(digest)
    require(case["case_id"] == cid and name not in package["excluded"]
            and original == case and original["owners_reviewed"] is False,
            f"{label}: stale or edited candidate")
    mapping = case["input_owners"]
    require(raw.get("input_owners", mapping) == mapping, f"{label}: conflicting owner map")
    inputs = raw["inputs"] + raw.get("response_files", [])
    require(len(inputs) == len(mapping), f"{label}: duplicate input path")
    sizes, files = {}, {}
    for item in inputs:
        path, size = item["path"], item["size"]
        real = item.get("real", "")
        require(type(size) is int and sizes.setdefault(item["sha256"], size) == size
                and "error" not in item and "\0" not in path and isinstance(real, str)
                and "\0" not in real
                and (not real or real.startswith("/") and os.path.normpath(real) == real),
                f"{label}: invalid input {path!r}")
        owner = mapping[path]
        require(owner and owner in inventory and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        # Check aliases in the capture namespace, preserving their raw keys.
        absolute = os.path.normpath(os.path.join(raw["cwd"], path))
        claim = item["sha256"], owner
        require(full not in (absolute, real) and files.setdefault(real or absolute, claim) == claim,
                f"{label}: overlapping or inconsistent input {path!r}")
    require(any(mapping[i["path"]] == cpv for i in raw["inputs"]),
            f"{label}: no target-owned input")
    # "approved" is the notice reader's digest selector. Omit all roles.
    fields = ("record", "case_id", "output", "inputs", "input_owners", "evidence")
    result = {key: case[key] for key in fields}
    result.update(response_files=responses, output_sha256=raw["output_sha256"])
    return result


def bind(captures, draft, selected, sources, provenance):
    packages, owners, inventories = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        installed, effective, inventory = metadata(root, cpv, package, sources[cpv], warnings)
        inventories[cpv] = inventory
        recipes.append(dict(cpv=cpv, effective=effective))
        directory = root / "records/links-bfd"
        # review_notices.coverage hashes siblings too, to detect duplicate captures.
        require(directory.resolve(strict=True) == directory and directory.is_dir(),
                f"{cpv}: unsafe links-bfd directory")
        for path in directory.glob("*.json"):
            check_capture.regular(directory, path.name)
        shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
                   if e.get("output_build_id")}
        approved, used = {}, {cpv}
        for row in sorted(records.values()):
            case = link(directory, row, package, installed, inventory, shipped)
            digest = row.digest
            approved[digest] = case
            used.update(case["input_owners"].values())
            for path, proof in case["evidence"].items():
                if "possible_generators" in proof:
                    owner = case["input_owners"][path]
                    warnings.append(f"{cpv} {digest}: verify generator {owner} for {path!r}")
            if case["response_files"]:
                warnings.append(f"{cpv} {digest}: verify response file expansion")
        packages[cpv] = dict(approved=approved, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"],
                             source_inputs=provenance[cpv]["inputs"])
        for owner in sorted(used):
            require(owner == cpv or owner not in draft["packages"],
                    f"{cpv}: cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: unexpected restriction attestation")
            entry = owner_terms(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                owners[owner] = {**sources[owner], **entry}
            else:
                require(owners.setdefault(owner, entry) == entry,
                        f"{owner}: conflicting installed terms")
                base[owner] = {k.upper(): entry[k] for k in ("license", "restrict") if k in entry}

    # The original checksum includes every inventory, even for unrelated CPVs.
    complete = selected.keys() == draft["packages"].keys()
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of draft. Global snapshot checksum not recomputed.")
    evidence = dict(review_required=True, packages=packages, owners=owners,
                    snapshot=snapshot, snapshot_checked=complete, extractor_sha256=PINS,
                    source_revision=extract.SOURCE, public_part=extract.PART)
    return evidence, recipes, [dict(cpv=c, flags=base[c]) for c in sorted(base)], warnings


def stage(args):
    captures = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    require(not os.path.lexists(args.out), "output must be new")
    require(not any(args.out.resolve().is_relative_to(root) for root in (captures, work)),
            "output inside captures or extractor output")
    sources = verified(work, "owners.json", PINS["owners.json"])["owners"]
    provenance = verified(work, "provenance.json", PINS["provenance.json"])
    for path in (args.draft, args.candidates):
        require(path.is_file() and not path.is_symlink(), f"expected regular file: {path}")
    candidates = args.candidates.read_bytes()
    selected, outside = selection(candidates)
    for cpv in selected:
        require(TARGETS[cpv]["file"] in provenance[cpv]["inputs"],
                f"{cpv}: distfile not in pinned provenance")
        for item in [*sources[cpv]["upstream"], *sources[cpv]["texts"].values()]:
            check_capture.regular(work, item["path"])
    draft = args.draft.read_bytes()
    evidence, recipes, base, warnings = bind(captures, parse(draft), selected, sources, provenance)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(candidates))
    shared = [r["cpv"] for r in base]
    unknown = sorted(c for c, o in evidence["owners"].items() if "restrict" not in o)

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The wave30part4 extractor writes its notice tree directly under work.
        gaps = review_notices.review(argparse.Namespace(
            captures=captures, sources=work, public_part=None, out=private / "notice-stage",
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence),
        ))
        missing = {f"{cpv}: unknown RESTRICT" for cpv in unknown}
        for issue in gaps["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(gaps["review_required"] is True and set(gaps["uncovered"]) == set(shared + unknown)
                and all(o["redistributable"] is False for o in gaps["owners"].values()),
                "unexpected notice coverage or review decision")
        gaps["warnings"].extend(warnings)
        gaps.update(shared_owners=shared, unknown_restrict=unknown, outside_part_rows=outside,
                    unselected_targets=sorted(TARGETS.keys() - selected.keys()),
                    snapshot_checked=evidence["snapshot_checked"])
        save("gaps.json", gaps)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(gaps["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--captures", type=Path, required=True, help="recaptured directory")
    parser.add_argument("--draft", type=Path, required=True, help="original review_owners.py JSON")
    parser.add_argument("--candidates", type=Path, required=True, help="CSV with " + ",".join(HEADER))
    parser.add_argument("--work", type=Path, required=True, help="extract_wave30part4.py output")
    parser.add_argument("--out", type=Path, required=True, help="new private directory")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError,
            csv.Error, RuntimeError) as error:
        parser.error(str(error))
    if status:
        print("Private notice draft has open issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
