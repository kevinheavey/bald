#!/usr/bin/env python3
"""Bind selected private debug inputs to verified installed c-ares evidence offline."""

import argparse
import csv
import io
import json
import os
import posixpath
import re
import sys
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices
import review_owners
import validate
from check_capture import regular
from review_owners import parse, require, sha, unique

CPV = "net-dns/c-ares-1.34.9"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
EVIDENCE = "a6cfd523e5bfbc7681055fad98b12321e33c41df76a6468144cee7c777d11073"


def checked(root, name, digest):
    raw = regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch for {name}")
    return parse(raw)


def recovered(work):
    root = work.resolve(strict=True)
    report = checked(root, "evidence.json", EVIDENCE)
    for name, digest in report["artifacts"].items():
        checked(root, name, digest)
    owner = report["owners"][CPV]
    for item in [*owner["upstream"], *owner["texts"].values()]:
        regular(root, item["path"])
        review_notices.checked(root, item["path"], item["sha256"])
    return report


def selection(data):
    reader = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    for row in reader:
        require(len(row) == len(HEADER) and all(row), f"incomplete row {reader.line_num}")
        cpv, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(cpv)
            and re.fullmatch("[0-9a-f]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and "\0" not in output,
            f"invalid candidate row {reader.line_num}",
        )
        records = selected.setdefault(cpv, {})
        require(
            cid not in ids and digest not in hashes and name not in records, "duplicate selection"
        )
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "empty selection")
    unique((cpv.replace("/", "__"), cpv) for cpv in selected)
    return selected


def recheck(captures, draft, selected):
    """Rescan selected consumers only. Full selections also bind the inventory hash."""
    require(selected.keys() <= draft["packages"].keys(), "unknown consumer")
    for target in selected:
        folder = captures / target.replace("/", "__")
        require(regular(folder, "status").read_bytes().strip() == b"0", f"{target}: failed build")
        regular(folder, "effective.json")
        regular(folder, "records/installed.json")
        links = folder / "records/links-bfd"
        require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
        for path in links.glob("*.json"):
            regular(links, path.name)
    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(h) for h in matches)
        and review_owners.SHA.fullmatch(draft["snapshot"]),
        "invalid draft hashes",
    )
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited ownership draft")
        return True
    for cpv, package in fresh["packages"].items():
        require(package == draft["packages"][cpv], f"stale draft package {cpv}")
    for cpv, owner in fresh["owners"].items():
        row = draft["owners"][cpv]
        observed = {k: v for k, v in row["observations"].items() if k in selected}
        require(dict(row, observations=observed) == owner, f"stale draft owner {cpv}")
    return False


def consumer(folder, target, package):
    flags = checked(folder, "effective.json", package["effective_sha256"])
    inst = checked(folder, "records/installed.json", package["installed_sha256"])
    category, pf = target.split("/")
    identity = {"target": target, "cpv": target, "CPV": target, "CATEGORY": category, "PF": pf}
    require(
        inst["target"] == target
        and all(flags.get(k, v) == v for k, v in identity.items())
        and isinstance(inst["input_owners"], dict),
        f"{target}: wrong target or installed map",
    )
    require(
        validate.string(flags["LICENSE"])
        and not review_owners.terms(flags)["blocked"]
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("USE", "RESTRICT")),
        f"{target}: missing or blocked terms",
    )
    for key in ("CFLAGS", "CXXFLAGS"):
        words = flags[key].split()
        require(
            [s for s in words if s.startswith("-O")][-1:] == ["-O0"]
            and [s for s in words if re.fullmatch("-g[0-3]?", s)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"{target}: invalid debug {key}",
        )
    packages = unique((p["cpv"], p) for p in inst["packages"])
    return inst["input_owners"], packages.get(CPV, {})


def candidate(folder, target, package, name, identity):
    cid, digest, output = identity
    rec = checked(folder / "records/links-bfd", name, digest)
    case = package["candidates"].get(digest)
    require(
        case
        and (case["case_id"], case["record"], case["output"]) == (cid, name, output)
        and rec.get("case_id", cid) == cid
        and rec.get("cp", package["cp"]) == package["cp"]
        and rec.get("configuration", "debug") == "debug"
        and check_capture.classify(rec, target) is None
        and type(rec["output_size"]) is int
        and validate.string(rec["argv0"])
        and isinstance(rec["args"], list)
        and all(isinstance(a, str) for a in rec["args"]),
        f"{name}: invalid candidate",
    )
    responses = [a[1:] for a in rec["args"] if a.startswith("@") and len(a) > 1]
    require(
        [item["path"] for item in rec.get("response_files", [])] == responses,
        f"{name}: response files disagree with arguments",
    )
    return rec, case


def installed_build(installed, reference):
    flags = {k: installed[k] for k in reference["flags"] if k in installed}
    issues = [
        f"missing or mismatched installed {k}"
        for k, v in reference["flags"].items()
        if flags.get(k) != v
    ]
    hashes = {}
    for key in ("ebuild_sha256", "build_environment_sha256", "environment_sha256"):
        if key in installed:
            hashes[key] = installed[key]
            field = "build_environment_sha256" if key == "environment_sha256" else key
            if installed[key] != reference[field]:
                issues.append(f"mismatched installed {key}")
    return {"flags": flags, "hashes": hashes, "issues": issues}


def store_check(store, obj):
    digest = obj["sha256"]
    path = regular(store, f"{digest[:2]}/{digest}.zst")
    raw = validate.decode_member(path.read_bytes(), obj["size"])
    require(len(raw) == obj["size"] and sha(raw) == digest, "private store mismatch")


def occurrences(rec, case, paths, report):
    obj = report["shared_object"]
    aliases = report["aliases"]
    real = next(iter(aliases.values()))["real_path"]
    known = {real, *aliases}
    for group in ("inputs", "response_files"):
        response = group == "response_files"
        for index, item in enumerate(rec.get(group, [])):
            name = item["path"]
            proposed = case["input_owners"][name]
            links = item.get("symlinks", [])
            require(
                "error" not in item
                and validate.integer(item["size"])
                and item.get("response_file", response) is response
                and item.get("real_path", item.get("real")) == item.get("real")
                and isinstance(links, list),
                "inconsistent record input",
            )
            # Wrong owners, aliases and input groups must not hide a conflicting use.
            names = {name, item.get("real"), *(link["link"] for link in links)} - {None}
            claims = [proposed, item.get("owner"), *case["evidence"][name].values()]
            relevant = (
                item["sha256"] == obj["sha256"]
                or known.intersection(names)
                or any(posixpath.normpath(n) in known for n in names)
                or any(
                    isinstance(c, str)
                    and review_owners.CPV.fullmatch(c)
                    and review_owners.cp(c) == "net-dns/c-ares"
                    for c in claims
                )
            )
            if not relevant:
                continue
            problems = []
            if proposed != CPV or item.get("owner", CPV) != CPV:
                problems.append("unresolved or conflicting owner")
            if paths.get(real) != CPV or any(paths.get(n, CPV) != CPV for n in names):
                problems.append("missing or conflicting installed owner")
            if item["sha256"] != obj["sha256"] or item["size"] != obj["size"]:
                problems.append("digest or size mismatch")
            if group != "inputs":
                problems.append("library appears as a response file")
            if (
                name not in aliases
                or item.get("real") != real
                or links != aliases[name]["symlinks"]
            ):
                problems.append("unverified path, resolution or symlink chain")
            yield {
                "group": group,
                "index": index,
                "path": name,
                "real": item.get("real"),
                "symlinks": links,
                "sha256": item["sha256"],
                "size": item["size"],
                "proposed_owner": proposed,
                "issues": problems,
                "store_checked": False,
            }


def bind(captures, draft, candidates, work, store=None):
    report = recovered(work)
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected a shared store directory")
    draft_data, csv_data = draft.read_bytes(), candidates.read_bytes()
    selection_map = selection(csv_data)
    draft = parse(draft_data)
    complete = recheck(captures, draft, selection_map)
    reference = report["installed"]
    obj = report["shared_object"]
    targets, uses, checked_stores = {}, [], set()
    missing_hashes = False
    for target, choices in sorted(selection_map.items()):
        folder = captures / target.replace("/", "__")
        package = draft["packages"][target]
        paths, installed = consumer(folder, target, package)
        objects = store or folder / "store"
        records = {}
        info = {k: package[k] for k in ("effective_sha256", "installed_sha256")}
        targets[target] = dict(info, records=records)
        for name, identity in sorted(choices.items()):
            cid, digest, output = identity
            rec, case = candidate(folder, target, package, name, identity)
            records[digest] = {"record": name, "case_id": cid, "output": output}
            for row in occurrences(rec, case, paths, report):
                if "installed" not in targets[target]:
                    targets[target]["installed"] = installed_build(installed, reference)
                build = targets[target]["installed"]
                hashes = build["hashes"]
                if "ebuild_sha256" not in hashes or not (
                    {"environment_sha256", "build_environment_sha256"} & hashes.keys()
                ):
                    missing_hashes = True
                row.update(target=target, capture_sha256=digest)
                row["issues"].extend(build["issues"])
                if CPV in draft["packages"]:
                    row["issues"].append("installed owner is also a draft target")
                if obj["sha256"] not in draft["release_matches"]:
                    row["issues"].append("missing release match")
                if not row["issues"]:
                    if store is None and not objects.exists() and not objects.is_symlink():
                        row["issues"].append("no private store for this target")
                    else:
                        if objects not in checked_stores:
                            store_check(objects, obj)
                            checked_stores.add(objects)
                        row["store_checked"] = True
                uses.append(row)
    owners = {}
    gaps = sorted({s for row in uses for s in row["issues"]})
    if not uses:
        gaps.append("No selected c-ares input.")
    elif gaps:
        gaps.insert(0, "Withheld for the entire selection.")
    else:
        entry = report["owners"][CPV]
        if missing_hashes:
            entry["exceptions"].append(
                "Private ebuild or environment hashes absent. The reference hashes describe "
                "only the pinned base. Verify the private installation separately."
            )
        owners[CPV] = entry
        gaps = entry["exceptions"]
    return {
        "review_required": True,
        "owners": owners,
        "gaps": {CPV: gaps},
        "uses": {CPV: uses},
        "targets": targets,
        "snapshot_checked": complete,
        "reference": {CPV: reference},
        "draft_sha256": sha(draft_data),
        "candidates_sha256": sha(csv_data),
        "evidence_sha256": EVIDENCE,
        "base_tar_sha256": report["base_tar_sha256"],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--store", type=Path, help="one shared store instead of per-target stores")
    args = parser.parse_args(argv)
    try:
        report = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        with open(
            args.out, "x", encoding="utf-8", opener=lambda path, flags: os.open(path, flags, 0o600)
        ) as stream:
            json.dump(report, stream, sort_keys=True, indent=2)
            stream.write("\n")
    except (
        OSError,
        KeyError,
        TypeError,
        ValueError,
        AttributeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))
    return 0 if report["owners"] else 1


if __name__ == "__main__":
    sys.exit(main())
