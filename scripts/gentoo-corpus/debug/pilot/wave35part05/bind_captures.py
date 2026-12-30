#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 05 notices to selected private GNU links offline."""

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
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, owner_terms
from pilot.wave33part02.bind_captures import check_link, checked, identity, notice_owners, terms
from pilot.wave35part05 import extract
import review_notices
import review_owners
from review_owners import parse, require, sha

# Byte-for-byte extract.prepare output. The pins cover every source and
# excerpt hash, USE variant, review note and both public revisions.
EXTRACTOR = {
    "owners.json": "0438ae2cb1c7b19cfbf0439b42f3b9a34d753aef0752c2ff385d7360bf3ecb2a",
    "members.json": "bbaa9cced9d69aefd2c456fb724b395a3b39df4bb1145711e4fdbc79adfa051a",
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
                and Path(name).name == name and Path(name).suffix == ".json"
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid candidate identity")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave35part05 candidates")
    return selected, outside


def metadata(root, cpv, package, source, audit, warnings):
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
            and isinstance(installed.get("target_elf", []), list), f"{cpv}: invalid inventory")
    identity(cpv, installed)
    identity(cpv, flags)
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in installed["packages"])
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    # review_owners.scan replaces a previous installation with the compile
    # environment. Check for contradictions first. Never fill missing fields.
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and len({old["restrict"], current["restrict"]} - {None}) <= 1,
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    archives = sorted(Path(name).name for name in audit["archives"])
    for key, choices in (("A", [archives]), ("USE", [sorted(u.split()) for u in audit["use"]])):
        if key in flags:
            require(sorted(flags[key].split()) in choices, f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    if os.path.lexists(root / "archives"):
        # capture_archives.py appends one line each time bashrc is sourced.
        lines = regular(root, "archives").read_text().splitlines()
        observed = {tuple(line.split()) for line in lines}
        require(len(observed) == 1 and sorted(next(iter(observed))) == archives
                and ("A" not in flags or tuple(flags["A"].split()) in observed),
                f"{cpv}: inconsistent compile archives")
    for key in ("CFLAGS", "CXXFLAGS"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to check debug flags")
            continue
        words = flags[key].split()
        require([w for w in words if w.startswith("-O")][-1:] == ["-O0"]
                and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
                in (["-g"], ["-g2"], ["-g3"]), f"{cpv}: invalid debug {key}")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def check_inputs(record, case, sizes, label, warnings):
    """Check aliases inside the guest. Never open a path from the invocation."""
    def absolute(path):
        return "/" + posixpath.normpath(posixpath.join(record["cwd"], path)).lstrip("/")

    owners = case["input_owners"]
    items = record["inputs"] + record.get("response_files", [])
    require(len(items) == len(owners) and record.get("input_owners", owners) == owners,
            f"{label}: duplicate path or conflicting owner map")
    output = absolute(record["output"])
    aliases = {}
    for item in items:
        path, digest, size = item["path"], item["sha256"], item["size"]
        owner = owners[path]
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        name = absolute(path)
        real = item.get("real", name)
        require(type(size) is int and sizes.setdefault(digest, size) == size
                and "error" not in item and "\0" not in path and isinstance(real, str) and "\0" not in real
                and real == absolute(real) and output not in (name, real)
                and aliases.setdefault(real, (digest, owner)) == (digest, owner),
                f"{label}: invalid or conflicting input {path!r}")
        if "possible_generators" in case["evidence"][path]:
            warnings.append(f"{label}: verify generator {owner} for {path!r}")


def links(root, records, package, installed, inventory, sizes, warnings):
    cpv = installed["target"]
    folder = root / "records/links-bfd"
    # The notice reader hashes siblings as well to detect duplicate captures.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        record = checked(folder, name, digest)
        # Includes check_capture.classify, the shim's output parser and
        # ordered @file checks, without expanding guest paths on this host.
        responses = check_link(record, cpv, label, warnings)
        identity(cpv, record.get("env", {}))
        require(re.fullmatch(r"(?:[\w+.-]+-)?ld(?:\.bfd)?", posixpath.basename(record["argv0"])),
                f"{label}: inconsistent GNU ld name")
        require(record.get("role") != "probe" and not record.get("probe")
                and record.get("EBUILD_PHASE") != "configure", f"{label}: configure probe")
        case = review_owners.candidate(record, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == record.get("case_id", cid) and case["output"] == output
                and record.get("record", name) == name and record.get("capture_sha256", digest) == digest
                and record.get("configuration", "debug") == "debug", f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(original == dict(case, record=name) and original["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited ownership candidate")
        check_inputs(record, case, sizes, label, warnings)
        require(any(case["input_owners"][i["path"]] == cpv for i in record["inputs"]),
                f"{label}: no target-owned input")
        # "approved" is review_notices' lookup by raw digest. Omit roles and decisions.
        selected[digest] = dict(record=name, case_id=cid, output=output,
                                output_sha256=record["output_sha256"], inputs=case["inputs"],
                                response_files=responses, input_owners=case["input_owners"],
                                evidence=case["evidence"])
    return selected


def bind(captures, draft, selected, sources, members):
    packages, inventories, observations, sizes = {}, {}, {}, {}
    recipes, warnings, source_gaps = [], [], {}
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        audit = members[cpv]
        inst, flags, inventory = metadata(root, cpv, package, sources[cpv], audit, warnings)
        inventories[cpv] = inventory
        cases = links(root, records, package, inst, inventory, sizes, warnings)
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

        archives = audit["archives"]
        packages[cpv] = dict(
            approved=cases, installed_sha256=package["installed_sha256"],
            effective_sha256=package["effective_sha256"],
            observations={owner: inventory[owner] for owner in used},
            archives={name: dict(sha256=a["sha256"], size=a["size"]) for name, a in archives.items()},
        )
        recipes.append(dict(cpv=cpv, effective=flags))
        source_gaps[cpv] = {
            name: {k: a[k] for k in ("unselected", "no_terms_marker", "no_credit_marker",
                                     "sane_exception_markers") if k in a}
            for name, a in archives.items()
        }

    # The checksum includes inventories for other parts that can be absent here.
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
    evidence = dict(review_required=True, packages=packages, owners=owners, snapshot=snapshot,
                    extractor_sha256=EXTRACTOR, source_revision=extract.REV,
                    public_revision=extract.PILOT, part=extract.PART)
    gaps = dict(shared_owners=[row["cpv"] for row in base], unknown_restrict=unknown,
                snapshot_checked=complete, unselected_targets=sorted(sources.keys() - selected.keys()),
                source_gaps=source_gaps)
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    sources = checked(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = checked(work, "members.json", EXTRACTOR["members.json"])
    candidates = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(candidates)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(candidates))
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

        # review_notices checks the selected source bytes against the pinned
        # owners index. Its optional public_part pins a different pilot.
        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = {f"{cpv}: unknown RESTRICT" for cpv in gaps["unknown_restrict"]}
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in unknown, issue)
        require(result["review_required"] is True and result["owners"].keys() == evidence["owners"].keys()
                and result["uncovered"].keys() == shared | gaps["unknown_restrict"].keys()
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        save("gaps.json", dict(result, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, help_text in (
        ("captures", "private recaptured directory"), ("draft", "original review_owners.py draft"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "offline extract.py output"), ("out", "new private directory"),
    ):
        parser.add_argument("--" + name, required=True, type=Path, help=help_text)
    args = parser.parse_args(argv)
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as error:
        parser.error(str(error))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
