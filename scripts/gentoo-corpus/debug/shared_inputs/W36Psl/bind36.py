#!/usr/bin/env python3
"""Match selected private GNU ld captures to verified libpsl evidence, offline."""

import argparse
import csv
import io
import json
import os
import re
import sys
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices
import review_owners
import validate
from psl_installed import BUILD, LIB, REAL, SHARED
from psl_sources import CP, CPV, DIST
from review_owners import parse, require, sha, unique

EVIDENCE = "29d9448f9aceff0d98393c9adb6786ddf5709abdd850e8f5f3864b0e63c98630"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def checked(root, name, digest):
    data = check_capture.regular(root, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {name}")
    return data


def recovered(work):
    report = parse(checked(work, "evidence.json", EVIDENCE))
    checked(work, "base-recipes.json", report["base_recipes_sha256"])
    checked(work, "references.json", report["references_sha256"])
    checked(work, "distfiles/" + DIST, report["source"]["archive"]["sha256"])
    owner = report["owners"][CPV]
    for entry in [*owner["upstream"], *owner["texts"].values()]:
        check_capture.regular(work, entry["path"])
        review_notices.checked(work, entry["path"], entry["sha256"])
    return report


def selection(data):
    reader = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    for row in reader:
        label = f"candidates row {reader.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete selection")
        target, case, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(target)
            and re.fullmatch("[0-9a-f]{24}", case)
            and review_owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and "\0" not in output,
            f"{label}: invalid selection",
        )
        names = selected.setdefault(target, {})
        require(
            case not in ids and digest not in hashes and name not in names,
            f"{label}: duplicate selection",
        )
        ids.add(case)
        hashes.add(digest)
        names[name] = (case, digest, output)
    require(selected, "empty selection")
    unique((target.replace("/", "__"), target) for target in selected)
    return selected


def check_draft(captures, selected, draft):
    require(selected.keys() <= draft["packages"].keys(), "unknown draft target")
    require(CPV not in draft["packages"], "libpsl is also a target")
    for target in selected:
        root = captures / target.replace("/", "__")
        require(check_capture.regular(root, "status").read_text().strip() == "0", "failed build")
        check_capture.regular(root, "effective.json")
        check_capture.regular(root, "records/installed.json")
        links = root / "records/links-bfd"
        require(links.is_dir() and links.resolve() == links, "unsafe links directory")
        for path in links.glob("*.json"):
            check_capture.regular(links, path.name)

    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(m) for m in matches)
        and review_owners.SHA.fullmatch(draft["snapshot"]),
        "invalid draft pins",
    )
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited draft")
        return True
    # A larger draft hashes inventories for unselected, possibly absent consumers.
    for target, entry in fresh["packages"].items():
        require(entry == draft["packages"][target], f"stale or edited draft: {target}")
    observed_owners = {
        cpv
        for cpv, owner in draft["owners"].items()
        if selected.keys() & owner["observations"].keys()
    }
    require(observed_owners == fresh["owners"].keys(), "stale or edited owner set")
    for cpv, entry in fresh["owners"].items():
        old = draft["owners"][cpv]
        observed = {k: v for k, v in old["observations"].items() if k in selected}
        require(dict(old, observations=observed) == entry, f"stale or edited owner: {cpv}")
    return False


def target_metadata(root, target, package):
    flags = parse(checked(root, "effective.json", package["effective_sha256"]))
    inst = parse(checked(root, "records/installed.json", package["installed_sha256"]))
    category, pf = target.split("/")
    identity = dict(cpv=target, CPV=target, target=target, CATEGORY=category, PF=pf)
    require(
        inst["target"] == target and all(flags.get(k, v) == v for k, v in identity.items()),
        "consumer mismatch",
    )
    require(
        validate.string(flags["LICENSE"])
        and not review_owners.terms(flags)["blocked"]
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("USE", "RESTRICT")),
        "invalid or restricted consumer terms",
    )
    for k in ("CFLAGS", "CXXFLAGS"):
        words = flags[k].split()
        require(
            [w for w in words if w.startswith("-O")][-1:] == ["-O0"]
            and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"invalid debug {k}",
        )
    require(isinstance(inst["input_owners"], dict), "invalid installed owners")
    return inst["input_owners"], unique((p["cpv"], p) for p in inst["packages"])


def selected_record(root, target, name, identity, package):
    cid, digest, output = identity
    case = package["candidates"].get(digest)
    require(
        case and (case["case_id"], case["record"], case["output"]) == (cid, name, output),
        f"missing or excluded candidate: {target} {name}",
    )
    record = parse(checked(root / "records/links-bfd", name, digest))
    require(
        record.get("case_id", cid) == cid
        and record.get("cp", package["cp"]) == package["cp"]
        and record.get("configuration", "debug") == "debug"
        and check_capture.classify(record, target) is None
        and type(record["output_size"]) is int
        and validate.string(record["argv0"])
        and isinstance(record["args"], list),
        f"invalid or excluded candidate: {target} {name}",
    )
    responses = [a[1:] for a in record["args"] if a.startswith("@") and len(a) > 1]
    require(
        [i["path"] for i in record.get("response_files", [])] == responses,
        "response files differ from arguments",
    )
    return record, case


def installed_build(report, package):
    reference = report["installed"]
    flags = {k: package[k] for k in BUILD if k in package}
    issues = [
        f"missing or mismatched installed {k}"
        for k in BUILD
        if flags.get(k) != reference["fields"][k]
    ]
    hashes = {}
    for k in ("ebuild_sha256", "build_environment_sha256", "environment_sha256"):
        if k in package:
            key = "build_environment_sha256" if k == "environment_sha256" else k
            hashes[key] = package[k]
            if package[k] != reference[key]:
                issues.append(f"mismatched installed {k}")
    return dict(flags=flags, hashes=hashes, issues=issues)


def relevant(item, proposed, proof):
    # A bad owner must not hide matching bytes or an installed path, or vice versa.
    names = [item["path"], item.get("real"), item.get("real_path")]
    for link in item.get("symlinks", []):
        names.extend((link["link"], link["target"]))
    claims = (proposed, item.get("owner"), *proof.values())
    return (
        item["sha256"] == SHARED
        or any(
            n and Path(n).name in (Path(LIB).name, "libpsl.so.5", Path(REAL).name) for n in names
        )
        or any(
            isinstance(c, str) and review_owners.CPV.fullmatch(c) and review_owners.cp(c) == CP
            for c in claims
        )
    )


def input_issues(report, item, group, proposed, paths, matches):
    issues = []
    path = item["path"]
    ref = report["inputs"]["aliases"].get(path)
    if ref is None:
        issues.append("unverified spelling")
    elif item.get("symlinks", []) != ref["symlinks"]:
        issues.append("symlink chain mismatch")
    if group != "inputs" or item.get("response_file", False) is not False:
        issues.append("wrong input group")
    if item["sha256"] != SHARED or item["sha256"] not in matches:
        issues.append("not the shared release object")
    if type(item["size"]) is not int or item["size"] != report["objects"][SHARED]["size"]:
        issues.append("size mismatch")
    if item.get("real") != REAL or item.get("real_path", REAL) != REAL:
        issues.append("installed path mismatch")
    if proposed != CPV or item.get("owner", CPV) != CPV or paths.get(REAL) != CPV:
        issues.append("missing or conflicting owner")
    if any(paths.get(link["link"], CPV) != CPV for link in item.get("symlinks", [])):
        issues.append("conflicting installed symlink owner")
    return issues


def check_store(store, size):
    path = check_capture.regular(store, f"{SHARED[:2]}/{SHARED}.zst")
    data = validate.decode_member(path.read_bytes(), size)
    require(len(data) == size and sha(data) == SHARED, "private store digest mismatch")


def bind(captures, draft, candidates, work, store=None):
    report = recovered(work.resolve(strict=True))
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected a private store directory")
    raw, csv_data = draft.read_bytes(), candidates.read_bytes()
    draft, selected = parse(raw), selection(csv_data)
    complete = check_draft(captures, selected, draft)
    matches = set(draft["release_matches"])
    uses, targets, verified = [], {}, set()
    for target in sorted(selected):
        root = captures / target.replace("/", "__")
        package = draft["packages"][target]
        paths, packages = target_metadata(root, target, package)
        directory = store or root / "store"
        records = {}
        info = dict(
            installed_sha256=package["installed_sha256"],
            effective_sha256=package["effective_sha256"],
            records=records,
        )
        targets[target] = info
        for name, identity in sorted(selected[target].items()):
            record, case = selected_record(root, target, name, identity, package)
            cid, digest, output = identity
            records[digest] = dict(record=name, case_id=cid, output=output)
            for group in ("inputs", "response_files"):
                for index, item in enumerate(record.get(group, [])):
                    path = item["path"]
                    proposed = case["input_owners"][path]
                    require("error" not in item, "incomplete input capture")
                    if not relevant(item, proposed, case["evidence"][path]):
                        response = group == "response_files"
                        require(
                            type(item["size"]) is int
                            and item.get("response_file", response) is response
                            and item.get("real_path", item.get("real")) == item.get("real"),
                            f"inconsistent input metadata: {name} {path}",
                        )
                        continue
                    if "installed" not in info:
                        info["installed"] = installed_build(report, packages.get(CPV, {}))
                    issues = input_issues(report, item, group, proposed, paths, matches)
                    issues.extend(info["installed"]["issues"])
                    if not issues and directory not in verified:
                        if not directory.exists() and not directory.is_symlink():
                            issues.append("missing private store")
                        else:
                            check_store(directory, item["size"])
                            verified.add(directory)
                    uses.append(
                        dict(
                            target=target,
                            capture_sha256=digest,
                            group=group,
                            index=index,
                            path=path,
                            real=item.get("real"),
                            sha256=item["sha256"],
                            size=item["size"],
                            symlinks=item.get("symlinks", []),
                            proposed_owner=proposed,
                            issues=issues,
                            store_checked=not issues and directory in verified,
                        )
                    )
    owners = {}
    gaps = sorted({issue for row in uses for issue in row["issues"]})
    if not uses:
        gaps.append("No selected shared libpsl input.")
    elif gaps:
        gaps.insert(0, "libpsl withheld for the entire selection.")
    else:
        owner = report["owners"][CPV]
        gaps.extend(owner["exceptions"])
        if any(len(t["installed"]["hashes"]) != 2 for t in targets.values() if "installed" in t):
            gaps.append(
                "Missing private ebuild or saved environment hash. "
                "Verify the capture's build history independently."
            )
        owners[CPV] = dict(owner, exceptions=gaps, redistributable=False)
    return dict(
        review_required=True,
        owners=owners,
        uses={CPV: uses},
        targets=targets,
        gaps={CPV: gaps},
        snapshot_checked=complete,
        draft_sha256=sha(raw),
        candidates_sha256=sha(csv_data),
        evidence_sha256=EVIDENCE,
        base_tar_sha256=report["provenance"]["base_tar_sha256"],
        reference={CPV: report["installed"]},
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--store", type=Path, help="shared store instead of per-target stores")
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        with open(
            args.out, "x", encoding="utf-8", opener=lambda path, flags: os.open(path, flags, 0o600)
        ) as stream:
            json.dump(result, stream, sort_keys=True, indent=2)
            stream.write("\n")
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        AttributeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))
    return 0 if result["owners"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
