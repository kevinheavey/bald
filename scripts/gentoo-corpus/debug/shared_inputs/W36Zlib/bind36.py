#!/usr/bin/env python3
"""Check selected private debug links against the installed zlib owner. No decisions."""

import argparse
import csv
import io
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
import validate
from review_owners import parse, require, sha, unique
from shared_inputs.TerminalBase.terminal_base import ZLIB

# The extractor digest covers the recipe and reference log digests, installed
# builds, aliases with path issues, public pins and each notice file digest.
EVIDENCE = "26bb8d515a8a5e94bf0d5f2ca95c0a88feaff4069da9b5cf0fffb9517cbbd18f"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
HASHES = ("ebuild_sha256", "build_environment_sha256", "contents_sha256")
output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]


def recovered(work):
    data = check_capture.regular(work, "evidence.json").read_bytes()
    require(sha(data) == EVIDENCE, "wrong zlib evidence")
    report = parse(data)
    for name, digest in [
        ("base-recipes.json", report["base_recipes_sha256"]),
        ("references.jsonl", report["references"]["sha256"]),
    ]:
        require(
            validate.file_hash(check_capture.regular(work, name)) == digest,
            f"wrong {name}",
        )
    info = report["owners"][ZLIB]
    for item in [
        *info["texts"].values(),
        *info["upstream"],
        *report["source"]["related_notices"],
    ]:
        check_capture.regular(work, item["path"])
        review_notices.checked(work, item["path"], item["sha256"])
    return report


def selection(data):
    rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, cases, hashes = {}, set(), set()
    for row in rows:
        require(len(row) == len(HEADER) and all(row), f"incomplete row {rows.line_num}")
        cpv, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(cpv)
            and re.fullmatch("[a-f0-9]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and validate.string(output)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII),
            "invalid selection",
        )
        records = selected.setdefault(cpv, {})
        require(
            cid not in cases and digest not in hashes and name not in records,
            "duplicate selection",
        )
        records[name] = (cid, digest, output)
        cases.add(cid)
        hashes.add(digest)
    require(selected, "empty selection")
    unique((cpv.replace("/", "__"), cpv) for cpv in selected)
    return selected


def scan(captures, draft, selected):
    require(selected.keys() <= draft["packages"].keys(), "unknown selected package")
    for cpv in selected:
        folder = captures / cpv.replace("/", "__")
        require(
            check_capture.regular(folder, "status").read_text().strip() == "0",
            "build failed",
        )
        check_capture.regular(folder, "effective.json")
        check_capture.regular(folder, "records/installed.json")
        links = folder / "records/links-bfd"
        require(
            links.resolve(strict=True) == links and links.is_dir(),
            "unsafe links directory",
        )
        for path in links.glob("*.json"):
            check_capture.regular(links, path.name)
    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(d) for d in matches)
        and review_owners.SHA.fullmatch(draft["snapshot"]),
        "invalid draft",
    )
    if draft["packages"].keys() == selected.keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited draft")
        return True
    # A subset has no access to the other targets' installed inventories.
    for cpv, entry in fresh["packages"].items():
        require(entry == draft["packages"][cpv], f"stale draft for {cpv}")
    for cpv, owner in fresh["owners"].items():
        recorded = draft["owners"][cpv]
        subset = {k: v for k, v in recorded["observations"].items() if k in selected}
        require(dict(recorded, observations=subset) == owner, f"edited owner {cpv}")
    return False


def read_json(folder, name, digest):
    data = check_capture.regular(folder, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch for {name}")
    return parse(data)


def metadata(folder, cpv, package):
    inst = read_json(folder, "records/installed.json", package["installed_sha256"])
    flags = read_json(folder, "effective.json", package["effective_sha256"])
    category, pf = cpv.split("/")
    keys = {"cpv": cpv, "CPV": cpv, "target": cpv, "CATEGORY": category, "PF": pf}
    require(
        inst["target"] == cpv
        and all(flags.get(k, v) == v for k, v in keys.items())
        and isinstance(inst["input_owners"], dict),
        "target metadata mismatch",
    )
    require(
        validate.string(flags["LICENSE"])
        and not review_owners.terms(flags)["blocked"]
        and all(
            flags[k] == "" or validate.string(flags[k]) for k in ("USE", "RESTRICT")
        ),
        "missing or restricted target terms",
    )
    for key in ("CFLAGS", "CXXFLAGS"):
        words = flags[key].split()
        require(
            [w for w in words if w.startswith("-O")][-1:] == ["-O0"]
            and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"invalid debug {key}",
        )
    return inst, unique((p["cpv"], p) for p in inst["packages"])


def record(folder, cpv, name, identity, package):
    cid, digest, output = identity
    raw = read_json(folder / "records/links-bfd", name, digest)
    case = package["candidates"][digest]
    require(
        (case["case_id"], case["record"], case["output"]) == (cid, name, output)
        and raw.get("root_symlinks", validate.ROOT_LINKS) == validate.ROOT_LINKS
        and raw.get("case_id", cid) == cid
        and raw.get("cp", package["cp"]) == package["cp"]
        and raw.get("configuration", "debug") == "debug"
        and check_capture.classify(raw, cpv) is None
        and type(raw["output_size"]) is int
        and isinstance(raw["args"], list)
        and raw["args"]
        and all(validate.string(v) for v in [raw["argv0"], *raw["args"]]),
        "invalid candidate",
    )
    responses = [a[1:] for a in raw["args"] if a.startswith("@") and len(a) > 1]
    require(
        responses == [i["path"] for i in raw.get("response_files", [])],
        "response order",
    )
    if not responses:
        require(output_path(raw["args"]) == output, "output argument mismatch")
    return raw, case


def build_info(inst, packages, reference, base_sha):
    actual = packages.get(ZLIB, {})
    flags = {k: actual[k] for k in (*reference["flags"], "RESTRICT") if k in actual}
    issues = [
        f"missing or mismatched {k}"
        for k, v in reference["flags"].items()
        if flags.get(k) != v
    ]
    if "RESTRICT" in flags and flags["RESTRICT"] != reference["saved_restrict"]:
        issues.append("conflicting installed RESTRICT")
    if actual.get("FFLAGS"):
        issues.append("unexpected installed FFLAGS")
    if "A" in actual and actual["A"] != "zlib-1.4.tar.xz":
        issues.append("conflicting installed archive list")
    if inst.get("base_tar_sha256", base_sha) != base_sha:
        issues.append("conflicting base tar hash")
    hashes = {}
    for key in (*HASHES, "environment_sha256"):
        if key in actual:
            alias = "build_environment_sha256" if key == "environment_sha256" else key
            hashes[alias] = actual[key]
            if actual[key] != reference[alias]:
                issues.append(f"mismatched {key}")
    return {"flags": flags, "hashes": hashes, "issues": issues}


def uses(cpv, raw, case, paths, reference, aliases):
    lib = reference["library"]
    names = {lib["path"], *aliases}
    for group in ("inputs", "response_files"):
        for index, item in enumerate(raw.get(group, [])):
            path = item["path"]
            real = item.get("real", path)
            require(
                type(item["size"]) is int
                and "error" not in item
                and validate.string(real)
                and item.get("response_file", group == "response_files")
                is (group == "response_files")
                and item.get("real_path", real) == real,
                "invalid input metadata",
            )
            owner = case["input_owners"][path]
            links = item.get("symlinks", [])
            claims = [owner, item.get("owner"), *case["evidence"][path].values()]
            # A wrong assignment must not make a conflicting use disappear.
            # Normalized names are only a reason to investigate. Accept only
            # the original spelling and exact chain from the verified base.
            leads = {path, real, *(link["link"] for link in links)}
            leads.update(
                posixpath.normpath(posixpath.join(raw["cwd"], p)) for p in (path, real)
            )
            if (
                item["sha256"] != lib["sha256"]
                and names.isdisjoint(leads)
                and not any(
                    isinstance(c, str)
                    and review_owners.CPV.fullmatch(c)
                    and review_owners.cp(c) == "sys-libs/zlib"
                    for c in claims
                )
            ):
                continue
            issues = []
            if (
                owner != ZLIB
                or item.get("owner", ZLIB) != ZLIB
                or paths.get(real) != ZLIB
            ):
                issues.append("missing or conflicting installed owner")
            if group != "inputs" or (item["size"], item["sha256"]) != (
                lib["size"],
                lib["sha256"],
            ):
                issues.append("wrong input group, size or digest")
            alias = aliases.get(path)
            if (
                not alias
                or alias["issues"]
                or links != alias["symlinks"]
                or real != lib["path"]
            ):
                issues.append("unverified path, real path or symlink chain")
            for link in links:
                name = link["link"]
                if name not in ("/lib", "/lib64") and paths.get(name, ZLIB) != ZLIB:
                    issues.append("conflicting installed symlink owner")
            yield {
                "target": cpv,
                "group": group,
                "index": index,
                "path": path,
                "real": real,
                "symlinks": links,
                "size": item["size"],
                "sha256": item["sha256"],
                "proposed_owner": owner,
                "issues": issues,
                "store_checked": False,
            }


def verify_store(store, item):
    digest = item["sha256"]
    blob = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    data = validate.decode_member(blob.read_bytes(), item["size"])
    require(
        len(data) == item["size"] and sha(data) == digest, "private object mismatch"
    )


def supplement(source, uses, targets):
    if not uses:
        return {}, ["No selected zlib input."]
    problems = {issue for row in uses for issue in row["issues"]}
    if problems:
        return {}, ["Withheld across the entire selection.", *sorted(problems)]
    owner = dict(source["owners"][ZLIB], redistributable=False)
    gaps = list(owner["exceptions"])
    if any(row["installed_restrict"] is None for row in uses):
        del owner["restrict"]
        gaps.append(
            "Private RESTRICT missing. Verify it independently before supplying a value."
        )
    if not all(row["store_checked"] for row in uses):
        gaps.append("Private store absent. Only recorded input metadata matched.")
    for item in targets.values():
        build = item["installed"].get(ZLIB)
        if build and set(build["hashes"]) != set(HASHES):
            gaps.append(
                "Private build hashes incomplete. Public hashes describe the base only."
            )
            break
    owner["exceptions"] = gaps.copy()
    return {ZLIB: owner}, gaps


def bind(captures, draft, candidates, work, store=None):
    source = recovered(work.resolve(strict=True))
    reference = source["reference"]["base"]
    aliases = unique((a["path"], a) for a in source["aliases"])
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected a shared store")
    raw_draft, csv_data = draft.read_bytes(), candidates.read_bytes()
    draft, selected = parse(raw_draft), selection(csv_data)
    complete = scan(captures, draft, selected)
    matches = set(draft["release_matches"])
    targets, observed, verified = {}, [], set()
    for cpv, rows in sorted(selected.items()):
        folder = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        inst, packages = metadata(folder, cpv, package)
        objects = store or folder / "store"
        present = os.path.lexists(objects)
        if present:
            require(
                objects.resolve(strict=True) == objects and objects.is_dir(),
                "unsafe store",
            )
        records, installed = {}, {}
        for name, identity in sorted(rows.items()):
            cid, digest, output = identity
            raw, case = record(folder, cpv, name, identity, package)
            records[digest] = {"case_id": cid, "record": name, "output": output}
            for row in uses(cpv, raw, case, inst["input_owners"], reference, aliases):
                if ZLIB not in installed:
                    installed[ZLIB] = build_info(
                        inst, packages, reference, source["base_tar_sha256"]
                    )
                build = installed[ZLIB]
                row.update(
                    capture_sha256=digest,
                    installed_restrict=build["flags"].get("RESTRICT"),
                )
                row["issues"].extend(build["issues"])
                if ZLIB in draft["packages"]:
                    row["issues"].append("zlib is a draft target")
                if row["sha256"] not in matches:
                    row["issues"].append("missing release match")
                if not row["issues"] and present:
                    if objects not in verified:
                        verify_store(objects, row)
                        verified.add(objects)  # Exactly one eligible digest.
                    row["store_checked"] = True
                observed.append(row)
        targets[cpv] = {
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "records": records,
            "installed": installed,
        }
    owners, gaps = supplement(source, observed, targets)
    if not complete:
        gaps.append(
            "Only selected targets were rescanned. Global draft snapshot not checked."
        )
    return {
        "review_required": True,
        "owners": owners,
        "gaps": {ZLIB: gaps},
        "uses": {ZLIB: observed},
        "draft_sha256": sha(raw_draft),
        "candidates_sha256": sha(csv_data),
        "snapshot_checked": complete,
        "targets": targets,
        "reference": {ZLIB: reference},
        "evidence_sha256": EVIDENCE,
        "base_tar_sha256": source["base_tar_sha256"],
        "limitations": source["gaps"],
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument(
        "--store", type=Path, help="shared private store instead of per-target stores"
    )
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        data = json.dumps(result, indent=2, sort_keys=True) + "\n"
        with open(
            args.out,
            "x",
            encoding="utf-8",
            opener=lambda name, flags: os.open(name, flags, 0o600),
        ) as out:
            out.write(data)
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
    return int(
        not result["owners"]
        or any(
            not r["store_checked"] or r["installed_restrict"] is None
            for r in result["uses"][ZLIB]
        )
    )


if __name__ == "__main__":
    raise SystemExit(main())
