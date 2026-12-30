#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow==27.0.0", "pyelftools==0.33", "zstandard==0.26.0"]
# ///
"""Bind private candidates to verified bglibs evidence offline. No decisions."""

import argparse
import csv
import json
import os
import posixpath
import re
import runpy
import sys
from pathlib import Path

import zstandard

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import review_notices
import review_owners
from pilot.wave32part07.bind_captures import read_package, selection
from producer_gate import load_object
from review_owners import SHA, parse, require, sha, unique
from validate import string

CPV = "dev-libs/bglibs-2.04-r5"
EVIDENCE = "a0ea4d035b7748f7c159a2ea3d539dabeb88ff442c1836338eb29a3046680b53"
output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]


def recovered(work):
    """Check all reports and attachments, including those outside the selection."""
    def checked(root, name, digest):
        check_capture.regular(root, name)
        return review_notices.checked(root, name, digest)

    report = parse(checked(work, "evidence.json", EVIDENCE))
    owner = report["owners"][CPV]
    for item in [*owner["upstream"], *owner["texts"].values()]:
        checked(work / "sources", item["path"], item["sha256"])
    reports = {k: parse(checked(work, k, v)) for k, v in report["files"].items()}
    dep = reports["installed.json"]["dependency"]
    ref = {k: dep[k] for k in ("gpkg_sha256", "flags", "saved_restrict", "saved_fortran",
                               "ebuild_sha256", "build_environment_sha256")}
    return report, ref, reports["roles.json"]["release_consumers"]


def target_flags(target, flags):
    category, pf = target.split("/")
    identity = {"cpv": target, "CPV": target, "target": target, "CATEGORY": category, "PF": pf}
    require(all(flags.get(k, v) == v for k, v in identity.items())
            and string(flags["LICENSE"])
            and all(flags[k] == "" or string(flags[k]) for k in ("USE", "RESTRICT"))
            and not review_owners.terms(flags)["blocked"], f"{target}: bad identity or terms")
    for key in ("CFLAGS", "CXXFLAGS"):
        words = flags[key].split()
        levels = [w for w in words if re.fullmatch("-g(?:gdb)?[0-3]?", w)]
        require([w for w in words if w.startswith("-O")][-1:] == ["-O0"]
                and levels[-1:] in (["-g"], ["-g2"], ["-g3"]), f"{target}: invalid {key}")


def check_draft(root, draft, selected):
    """Reconstruct unedited draft rows, including unselected sibling records."""
    metadata = {}
    for target, records in selected.items():
        unique((r[1], d) for d, r in records.items())
        folder = root / target.replace("/", "__")
        require(check_capture.regular(folder, "status").read_bytes().strip() == b"0",
                f"{target}: failed build")
        packages, paths, _, links = read_package(root, target, draft["packages"][target])
        target_flags(target, packages[target])
        metadata[target] = packages, paths, links

    fresh, inventory = review_owners.scan(root, selected)
    matches = draft["release_matches"]
    require(matches == sorted(set(matches)) and all(SHA.fullmatch(d) for d in matches)
            and SHA.fullmatch(draft["snapshot"]), "invalid release matches or snapshot")

    def same(a, b):
        return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)

    full = selected.keys() == draft["packages"].keys()
    if full:
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(same(fresh, draft), "stale or edited draft")
    else:
        for target, package in fresh["packages"].items():
            require(same(package, draft["packages"][target]), f"{target}: stale package")
        # A subset lacks inventory for the other targets. Check selected
        # observations in both directions and do not attest the batch snapshot.
        owners = {}
        for cpv, entry in draft["owners"].items():
            observed = {k: v for k, v in entry["observations"].items() if k in selected}
            if observed:
                owners[cpv] = dict(entry, observations=observed)
        require(same(fresh["owners"], owners), "stale or edited owners")
    return metadata, full


def selected_record(target, package, links, digest, identity):
    cid, name, output = identity
    case = package["candidates"].get(digest)
    require(case and (case["case_id"], case["record"], case["output"]) == identity,
            f"{target}: missing candidate or wrong selection {name}")
    raw = check_capture.regular(links, name).read_bytes()
    require(sha(raw) == digest, f"{target}: wrong capture digest")
    rec = parse(raw)
    require(rec.get("case_id", cid) == cid, f"{target}: case ID mismatch in {name}")
    require(rec.get("cp", package["cp"]) == package["cp"]
            and rec.get("configuration", "debug") == "debug"
            and rec.get("input_owners", case["input_owners"]) == case["input_owners"]
            and check_capture.classify(rec, target) is None
            and type(rec["output_size"]) is int and string(rec["argv0"])
            and isinstance(rec["args"], list) and all(string(a) for a in rec["args"]),
            f"{target}: invalid link or selection {name}")
    responses = [arg[1:] for arg in rec["args"] if arg.startswith("@") and len(arg) > 1]
    require([i["path"] for i in rec.get("response_files", [])] == responses,
            f"{target}: response file mismatch")
    if not responses:
        require(output_path(rec["args"]) == output, f"{target}: wrong output in arguments")
    return rec, case


def installed_build(package, ref):
    fields = ref["flags"]
    expected = dict(fields, RESTRICT=ref["saved_restrict"], **ref["saved_fortran"])
    observed = {k: package[k] for k in expected if k in package}
    issues = [f"missing or mismatched installed {k}" for k, v in expected.items()
              if (k in fields or k in observed) and observed.get(k) != v]
    hashes = {}
    for key in ("ebuild_sha256", "environment_sha256", "build_environment_sha256", "gpkg_sha256"):
        if key in package:
            field = "build_environment_sha256" if key == "environment_sha256" else key
            hashes[key] = package[key]
            if package[key] != ref[field]:
                issues.append(f"mismatched installed {key}")
    return dict(flags=observed, hashes=hashes, issues=issues)


def occurrences(target, rec, case, aliases, installed, matches):
    """Treat a path, digest or claim as a lead even if some other field conflicts."""
    known = set(aliases) | {a["real_path"] for a in aliases.values() if a["real_path"]}
    known.update(link["link"] for a in aliases.values() for link in a["symlinks"])
    digests = {a["sha256"] for a in aliases.values()}
    for group in ("inputs", "response_files"):
        response = group == "response_files"
        for index, item in enumerate(rec.get(group, [])):
            path, real = item["path"], item.get("real")
            links, digest = item.get("symlinks", []), item["sha256"]
            require("error" not in item and type(item["size"]) is int and string(path)
                    and (real is None or string(real)) and isinstance(links, list)
                    and all(string(link["link"]) and string(link["target"]) for link in links)
                    and item.get("response_file", response) is response
                    and item.get("real_path", real) == real, f"{target}: invalid input metadata")
            proposed = case["input_owners"][path]
            names = {path, real or path, *(link["link"] for link in links)}
            names.update(posixpath.normpath(posixpath.join(rec["cwd"], n)) for n in list(names))
            claims = [proposed, item.get("owner"), *case["evidence"][path].values(),
                      *(installed.get(n) for n in names)]
            related = any(isinstance(c, str) and review_notices.CPV.fullmatch(c)
                          and review_owners.cp(c) == "dev-libs/bglibs" for c in claims)
            if not (digest in digests or names & known or related):
                continue
            issues = []
            ref = aliases.get(path)
            if not ref:
                issues.append("unverified path spelling")
            else:
                if (digest, item["size"]) != (ref["sha256"], ref["size"]):
                    issues.append("wrong digest or size")
                if (real or "") != ref["real_path"] or links != ref["symlinks"]:
                    issues.append("real path or symlinks differ")
                if response != ref["response_file"]:
                    issues.append("wrong input group")
            if proposed != CPV or item.get("owner", CPV) != CPV:
                issues.append("unresolved or conflicting owner")
            if installed.get(real or path) != CPV or any(installed.get(n, CPV) != CPV for n in names):
                issues.append("missing or conflicting installed path owner")
            if digest not in matches:
                issues.append("missing release match")
            yield dict(target=target, group=group, index=index, path=path, real=real,
                       symlinks=links, sha256=digest, size=item["size"], proposed_owner=proposed,
                       issues=issues, store_checked=False)


def supplement(owner, uses, targets):
    if not uses:
        return {}, ["No selected bglibs input."]
    issues = {issue for row in uses for issue in row["issues"]}
    if issues:
        return {}, ["Withheld for the entire selection.", *sorted(issues)]
    notes = list(owner["exceptions"])
    entry = dict(owner, exceptions=notes, redistributable=False)
    for target in targets.values():
        if CPV not in target["installed"]:
            continue
        hashes = target["installed"][CPV]["hashes"]
        if ("ebuild_sha256" not in hashes
                or not {"environment_sha256", "build_environment_sha256"} & hashes.keys()):
            notes.append("Missing private ebuild or environment hash. Reference hashes are public only.")
            break
    if any(row["installed_restrict"] is None for row in uses):
        del entry["restrict"]
        notes.append("Missing private RESTRICT. Verify separately before supplying a value.")
    if not all(row["store_checked"] for row in uses):
        notes.append("Private store absent. Only recorded metadata was compared for those rows.")
    return {CPV: entry}, notes


def bind(captures, draft, candidates, work, store=None):
    report, ref, consumers = recovered(work.resolve(strict=True))
    root = captures.resolve(strict=True)
    if store is not None:
        require(store.is_dir() and not store.is_symlink(), "expected a shared store directory")
        store = store.resolve(strict=True)
    raw, csv_data = draft.read_bytes(), candidates.read_bytes()
    draft = parse(raw)
    selected, skipped = selection(csv_data, draft["packages"])
    require(not skipped, "unknown target in selection")
    unique((t.replace("/", "__"), t) for t in draft["packages"])
    metadata, full = check_draft(root, draft, selected)
    matches = set(draft["release_matches"])
    uses, targets, verified = [], {}, set()
    for target in sorted(selected):
        package = draft["packages"][target]
        packages, installed, links = metadata[target]
        objects = store or links.parents[1] / "store"
        present = os.path.lexists(objects)
        observed, records = {}, {}
        for digest, identity in sorted(selected[target].items()):
            rec, case = selected_record(target, package, links, digest, identity)
            cid, name, output = identity
            # Release analogues are lookup keys only, never private role decisions.
            analogues = [key for key, row in consumers.items()
                         if (row["cpv"], row["cwd"], row["output"]) == (target, rec["cwd"], output)]
            records[digest] = dict(record=name, case_id=cid, output=output,
                                   release_analogues=analogues)
            for row in occurrences(target, rec, case, report["paths"], installed, matches):
                if CPV not in observed:
                    observed[CPV] = installed_build(packages.get(CPV, {}), ref)
                row["capture_sha256"] = digest
                row["installed_restrict"] = observed[CPV]["flags"].get("RESTRICT")
                row["issues"].extend(observed[CPV]["issues"])
                if CPV in draft["packages"]:
                    row["issues"].append("bglibs is also a draft target")
                if not row["issues"] and present:
                    obj = row["sha256"]
                    if (objects, obj) not in verified:
                        path = check_capture.regular(objects, f"{obj[:2]}/{obj}.zst")
                        require(path.stat().st_size <= 1 << 20, "unexpected store size")
                        load_object(path, obj, row["size"])
                        verified.add((objects, obj))
                    row["store_checked"] = True
                uses.append(row)
        targets[target] = dict(installed_sha256=package["installed_sha256"],
                               effective_sha256=package["effective_sha256"],
                               records=records, installed=observed)
    owners, gaps = supplement(report["owners"][CPV], uses, targets)
    return {
        "review_required": True, "redistributable": False,
        "owners": owners, "gaps": {CPV: gaps}, "uses": {CPV: uses}, "targets": targets,
        "draft_sha256": sha(raw), "candidates_sha256": sha(csv_data), "snapshot_checked": full,
        "evidence_sha256": EVIDENCE, "reference": {CPV: ref}, "limitations": report["limitations"],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("work", "captures", "draft", "candidates", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--store", type=Path, help="one shared private store")
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        data = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
        with open(args.out, "x", encoding="utf8",
                  opener=lambda path, flags: os.open(path, flags, 0o600)) as stream:
            stream.write(data)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, IndexError,
            csv.Error, zstandard.ZstdError) as exc:
        parser.error(str(exc))
    return int(not result["owners"] or any(
        not row["store_checked"] or row["installed_restrict"] is None
        for row in result["uses"][CPV]
    ))


if __name__ == "__main__":
    raise SystemExit(main())
