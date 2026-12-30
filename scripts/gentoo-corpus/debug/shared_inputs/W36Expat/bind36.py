#!/usr/bin/env python3
"""Join the pinned Expat evidence to selected private debug records offline."""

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
from check_capture import regular
from expat_sources import CP, CPV
from review_owners import SHA, parse, require, sha, unique

# Digest of the complete deterministic extractor report, including the hashes
# of the recipe, reference list, alias observations and each notice.
EVIDENCE = "98351a9d747b8e4443089ecefbdb2e90ebb839c903f0afdd336c8fce10a4676b"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def checked(root, name, digest):
    raw = regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch for {name}")
    return parse(raw)


def recovered(work):
    report = checked(work, "evidence.json", EVIDENCE)
    checked(work, "references.json", report["references_sha256"])
    checked(work, "base-recipes.json", report["base_recipes_sha256"])
    items = list(report["debug_target"]["internal_notices"])
    for group in (report["owners"][CPV], report["documentation"]):
        items.extend(group["upstream"])
        items.extend(group["texts"].values())
    for item in items:
        regular(work, item["path"])
        review_notices.checked(work, item["path"], item["sha256"])
    return report


def selection(raw):
    rows = csv.reader(io.StringIO(raw.decode(), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    for row in rows:
        label = f"candidates row {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete selection")
        cpv, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(cpv)
            and review_owners.cp(cpv) != CP
            and re.fullmatch("[0-9a-f]{24}", cid)
            and SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and validate.string(output),
            f"{label}: invalid consumer or record",
        )
        records = selected.setdefault(cpv, {})
        require(
            cid not in ids and digest not in hashes and name not in records,
            f"{label}: duplicate selection",
        )
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "empty selection")
    unique((cpv.replace("/", "__"), cpv) for cpv in selected)
    return selected


def check_draft(captures, selected, draft):
    """Recompute review_owners' snapshot or, for a subset, each selected projection."""
    require(selected.keys() <= draft["packages"].keys(), "unknown target")
    require(CPV not in draft["packages"], "Expat is also a draft target")
    for target in selected:
        folder = captures / target.replace("/", "__")
        require(regular(folder, "status").read_bytes().strip() == b"0", f"{target}: failed build")
        regular(folder, "effective.json")
        regular(folder, "records/installed.json")
        links = folder / "records/links-bfd"
        require(links.resolve(strict=True) == links and links.is_dir(), "unsafe record directory")
        for path in links.glob("*.json"):
            regular(links, path.name)
    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        SHA.fullmatch(draft["snapshot"])
        and matches == sorted(set(matches))
        and all(SHA.fullmatch(d) for d in matches),
        "invalid draft",
    )
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited ownership draft")
        return True
    for target, package in fresh["packages"].items():
        require(package == draft["packages"][target], f"stale draft for {target}")
    for cpv, owner in fresh["owners"].items():
        entry = draft["owners"][cpv]
        observations = {k: v for k, v in entry["observations"].items() if k in selected}
        require(dict(entry, observations=observations) == owner, f"stale draft for {cpv}")
    return False


def metadata(folder, target, package):
    inst = checked(folder, "records/installed.json", package["installed_sha256"])
    flags = checked(folder, "effective.json", package["effective_sha256"])
    category, pf = target.split("/")
    identity = dict(cpv=target, CPV=target, target=target, CATEGORY=category, PF=pf)
    require(
        inst["target"] == target
        and all(flags.get(k, v) == v for k, v in identity.items())
        and isinstance(inst["input_owners"], dict),
        f"{target}: conflicting metadata",
    )
    require(
        validate.string(flags["LICENSE"])
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("USE", "RESTRICT"))
        and not review_owners.terms(flags)["blocked"],
        f"{target}: missing or blocked terms",
    )
    for k in ("CFLAGS", "CXXFLAGS"):
        words = flags[k].split()
        require(
            [w for w in words if w.startswith("-O")][-1:] == ["-O0"]
            and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"{target}: invalid debug {k}",
        )
    packages = unique((p["cpv"], p) for p in inst["packages"])
    return inst["input_owners"], packages.get(CPV, {})


def record(folder, target, name, identity, package):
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
        and isinstance(rec["args"], list),
        f"{target}: invalid or excluded candidate {name}",
    )
    responses = [a[1:] for a in rec["args"] if a.startswith("@") and len(a) > 1]
    require(
        [i["path"] for i in rec.get("response_files", [])] == responses, "response files differ"
    )
    return rec, case


def build_evidence(info, ref):
    flags = {k: info[k] for k in ref["flags"] if k in info}
    issues = [
        f"missing or mismatched installed {k}" for k, v in ref["flags"].items() if flags.get(k) != v
    ]
    hashes = {}
    for key in ("ebuild_sha256", "build_environment_sha256", "environment_sha256"):
        if key in info:
            name = "build_environment_sha256" if key == "environment_sha256" else key
            if info[key] != ref[name]:
                issues.append(f"mismatched installed {key}")
            hashes[name] = info[key]
    return dict(flags=flags, hashes=hashes, issues=issues)


def observations(rec, case, shared, paths):
    """Treat digest, path and owner as independent leads. Require agreement on every use."""
    aliases = shared["aliases"]
    real = shared["installed_path"]
    for group in ("inputs", "response_files"):
        for index, item in enumerate(rec.get(group, [])):
            path = item["path"]
            claimed = case["input_owners"][path]
            require(
                "error" not in item
                and type(item["size"]) is int
                and item.get("response_file", group == "response_files")
                is (group == "response_files")
                and item.get("real_path", item.get("real")) == item.get("real"),
                "inconsistent input metadata",
            )
            links = item.get("symlinks", [])
            names = [path, item.get("real"), *(link["link"] for link in links)]
            claims = [
                claimed,
                item.get("owner"),
                *case["evidence"][path].values(),
                *(paths.get(n) for n in names),
            ]
            if not (
                item["sha256"] == shared["sha256"]
                or any(n in aliases for n in names)
                or any(
                    isinstance(c, str)
                    and review_owners.CPV.fullmatch(c)
                    and review_owners.cp(c) == CP
                    for c in claims
                )
            ):
                continue
            issues = []
            if claimed != CPV or item.get("owner", CPV) != CPV or paths.get(real) != CPV:
                issues.append("missing or conflicting installed owner")
            if any(paths.get(n, CPV) != CPV for n in names if n):
                issues.append("conflicting path owner")
            if item["sha256"] != shared["sha256"] or item["size"] != shared["size"]:
                issues.append("wrong input digest or size")
            if group != "inputs":
                issues.append("unexpected response file")
            if path not in aliases:
                issues.append("unknown input spelling")
            else:
                alias = aliases[path]
                issues.extend(alias["issues"])
                if item.get("real", "") != alias["real"] or links != alias["symlinks"]:
                    issues.append("wrong real path or symlink chain")
            yield dict(
                path=path,
                real=item.get("real"),
                symlinks=links,
                group=group,
                index=index,
                sha256=item["sha256"],
                size=item["size"],
                proposed_owner=claimed,
                store_checked=False,
                issues=issues,
            )


def check_store(store, shared):
    digest = shared["sha256"]
    path = regular(store, f"{digest[:2]}/{digest}.zst")
    raw = validate.decode_member(path.read_bytes(), shared["size"])
    require(len(raw) == shared["size"] and sha(raw) == digest, "store mismatch")


def bind(captures, draft, candidates, work, store=None):
    report = recovered(work.resolve(strict=True))
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected shared store directory")
    raw = draft.read_bytes()
    csv_data = candidates.read_bytes()
    selected = selection(csv_data)
    draft = parse(raw)
    snapshot = check_draft(captures, selected, draft)
    [shared] = report["inputs"].values()
    ref = {k: report["base"][k] for k in ("flags", "ebuild_sha256", "build_environment_sha256")}
    targets, uses, verified = {}, [], set()
    for target, records in sorted(selected.items()):
        folder = captures / target.replace("/", "__")
        package = draft["packages"][target]
        paths, info = metadata(folder, target, package)
        objects = store or folder / "store"
        if store is None and not objects.exists() and not objects.is_symlink():
            objects = None
        selected_records, installed = {}, {}
        for name, identity in sorted(records.items()):
            cid, digest, output = identity
            rec, case = record(folder, target, name, identity, package)
            selected_records[digest] = dict(record=name, case_id=cid, output=output)
            for row in observations(rec, case, shared, paths):
                if CPV not in installed:
                    installed[CPV] = build_evidence(info, ref)
                row.update(
                    target=target, capture_sha256=digest, installed_restrict=info.get("RESTRICT")
                )
                row["issues"].extend(installed[CPV]["issues"])
                if shared["sha256"] not in draft["release_matches"]:
                    row["issues"].append("missing release match")
                if not row["issues"] and objects is not None:
                    if objects not in verified:
                        check_store(objects, shared)
                        verified.add(objects)
                    row["store_checked"] = True
                uses.append(row)
        targets[target] = dict(
            installed=installed,
            records=selected_records,
            installed_sha256=package["installed_sha256"],
            effective_sha256=package["effective_sha256"],
        )

    owners = {}
    issues = {issue for row in uses for issue in row["issues"]}
    if not uses:
        notes = ["No selected installed Expat input."]
    elif issues:
        notes = ["Expat withheld for the whole selection.", *sorted(issues)]
    else:
        notes = list(report["owners"][CPV]["exceptions"])
        if any(
            CPV in t["installed"] and len(t["installed"][CPV]["hashes"]) != 2
            for t in targets.values()
        ):
            notes.append(
                "Missing private ebuild or environment digest. Confirm build history separately."
            )
        if not all(row["store_checked"] for row in uses):
            notes.append(
                "Private store absent. Only capture metadata matched for those observations."
            )
        owners[CPV] = dict(report["owners"][CPV], exceptions=notes, redistributable=False)
    return dict(
        review_required=True,
        draft_sha256=sha(raw),
        candidates_sha256=sha(csv_data),
        snapshot_checked=snapshot,
        evidence_sha256=EVIDENCE,
        base_tar_sha256=report["pilot_provenance"]["base_tar_sha256"],
        reference={CPV: ref},
        uses={CPV: uses},
        targets=targets,
        owners=owners,
        gaps={CPV: notes},
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("work", "captures", "draft", "candidates", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--store", type=Path, help="shared store instead of each target's store/")
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        with open(
            args.out, "x", encoding="utf-8", opener=lambda name, flags: os.open(name, flags, 0o600)
        ) as stream:
            json.dump(result, stream, sort_keys=True, indent=2)
            stream.write("\n")
    except (
        ValueError,
        OSError,
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as error:
        parser.error(str(error))
    return int(not result["owners"] or not all(row["store_checked"] for row in result["uses"][CPV]))


if __name__ == "__main__":
    raise SystemExit(main())
