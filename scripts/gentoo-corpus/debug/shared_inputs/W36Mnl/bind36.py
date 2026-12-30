"""Join selected private links to verified libmnl evidence. See README.md.

Uses the Flex bind35 CSV and offline supplement conventions. The Flex
adapter is on rollup/corpus only. Use the main tree's reviewers directly.
"""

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
from review_owners import parse, require, sha, unique

CPV = "net-libs/libmnl-1.0.5"
EVIDENCE = "e9143ffcf734b5ffafa3fd6f041a1d0bb5c77906d455ff70ca459cbde7105d91"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
# The installed fields that collect.py saves for this base package.
FIELDS = (
    "BUILD_ID",
    "BUILD_TIME",
    "BINPKGMD5",
    "SLOT",
    "CHOST",
    "EAPI",
    "repository",
    "CFLAGS",
    "CXXFLAGS",
    "LDFLAGS",
    "INHERITED",
    "LICENSE",
    "USE",
    "IUSE",
    "KEYWORDS",
)
HASHES = ("ebuild_sha256", "build_environment_sha256")


def checked(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"{name}: SHA-256 mismatch")
    return parse(raw)


def recovered(root):
    evidence = checked(root, "evidence.json", EVIDENCE)
    files = evidence["files"]
    mapping = checked(root, "mapping.json", files["mapping.json"])
    checked(root, "base-recipes.json", files["base-recipes.json"])
    owner = evidence["owners"][CPV]
    for item in (
        *owner["upstream"],
        *owner["texts"].values(),
        *mapping["notices"]["examples_only"],
    ):
        check_capture.regular(root, item["path"])
        review_notices.checked(root, item["path"], item["sha256"])
    return owner, mapping


def selection(data):
    reader = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    for row in reader:
        label = f"CSV row {reader.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete selection")
        target, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(target)
            and re.fullmatch("[0-9a-f]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and "\0" not in output
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII),
            f"{label}: invalid selection",
        )
        records = selected.setdefault(target, {})
        require(
            cid not in ids and digest not in digests and name not in records,
            f"{label}: duplicate selection",
        )
        records[name] = (cid, digest, output)
        ids.add(cid)
        digests.add(digest)
    require(selected, "no candidates selected")
    unique((target.replace("/", "__"), target) for target in selected)
    return selected


def check_draft(captures, draft, selected):
    require(selected.keys() <= draft["packages"].keys(), "unknown selected target")
    for target in selected:
        root = captures / target.replace("/", "__")
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0", "build failed")
        check_capture.regular(root, "effective.json")
        check_capture.regular(root, "records/installed.json")
        links = root / "records/links-bfd"
        require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
        for path in links.glob("*.json"):
            check_capture.regular(links, path.name)

    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        isinstance(matches, list)
        and matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(d) for d in matches),
        "invalid release matches",
    )
    require(review_owners.SHA.fullmatch(draft["snapshot"]), "invalid snapshot")
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited ownership draft")
        return True
    # A partial batch cannot reproduce the digest of absent inventories.
    for cpv, package in fresh["packages"].items():
        require(package == draft["packages"][cpv], "edited draft package")
    for cpv, entry in fresh["owners"].items():
        row = draft["owners"][cpv]
        subset = {k: v for k, v in row["observations"].items() if k in selected}
        require(entry == dict(row, observations=subset), "edited draft owner")
    return False


def metadata(root, cpv, package):
    inst = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    category, pf = cpv.split("/")
    identity = {"cpv": cpv, "CPV": cpv, "target": cpv, "CATEGORY": category, "PF": pf}
    require(
        inst["target"] == cpv
        and isinstance(inst["input_owners"], dict)
        and all(flags.get(k, v) == v for k, v in identity.items()),
        "target mismatch",
    )
    require(
        validate.string(flags["LICENSE"])
        and not review_owners.terms(flags)["blocked"]
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("RESTRICT", "USE")),
        "invalid or restricted target",
    )
    for field in ("CFLAGS", "CXXFLAGS"):
        tokens = flags[field].split()
        require(
            [t for t in tokens if t.startswith("-O")][-1:] == ["-O0"]
            and [t for t in tokens if re.fullmatch("-g[0-3]?", t)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"invalid debug {field}",
        )
    packages = unique((p["cpv"], p) for p in inst["packages"])
    return inst["input_owners"], packages.get(CPV, {})


def record(root, target, package, name, identity):
    cid, digest, output = identity
    rec = checked(root / "records/links-bfd", name, digest)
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
        and all(validate.string(arg) for arg in rec["args"])
        and rec.get("input_owners", case["input_owners"]) == case["input_owners"],
        f"{name}: invalid or excluded record",
    )
    responses = [arg[1:] for arg in rec["args"] if arg.startswith("@") and len(arg) > 1]
    require(
        [i["path"] for i in rec.get("response_files", [])] == responses, "response file mismatch"
    )
    return rec, case


def build_evidence(installed, base):
    flags = {key: installed[key] for key in (*FIELDS, "RESTRICT") if key in installed}
    issues = [f"missing or mismatched {k}" for k in FIELDS if flags.get(k) != base["flags"][k]]
    if "RESTRICT" in flags and flags["RESTRICT"] != base["saved"]["RESTRICT"]:
        issues.append("conflicting installed RESTRICT")
    hashes = {}
    for k in (*HASHES, "environment_sha256"):
        if k in installed:
            key = "build_environment_sha256" if k == "environment_sha256" else k
            hashes[key] = installed[k]
            if installed[k] != base[key]:
                issues.append(f"conflicting {k}")
    return {"flags": flags, "hashes": hashes, "issues": issues}


def observations(rec, case, shared, paths):
    # A conflicting owner must not hide a match by digest or path, or vice versa.
    aliases = {a["path"]: a for a in shared["aliases"]}
    known = {*aliases, shared["installed_path"]}
    for group in ("inputs", "response_files"):
        response = group == "response_files"
        for index, item in enumerate(rec.get(group, [])):
            path, real = item["path"], item.get("real")
            require(
                "error" not in item
                and type(item["size"]) is int
                and item.get("real_path", real) == real
                and item.get("response_file", response) is response,
                "inconsistent input metadata",
            )
            proposed = case["input_owners"][path]
            claims = [proposed, item.get("owner"), *case["evidence"][path].values()]
            if not (
                item["sha256"] == shared["sha256"]
                or path in known
                or real in known
                or any(
                    isinstance(v, str)
                    and review_owners.CPV.fullmatch(v)
                    and review_owners.cp(v) == review_owners.cp(CPV)
                    for v in claims
                )
            ):
                continue
            issues = []
            if proposed != CPV or item.get("owner", CPV) != CPV or paths.get(real) != CPV:
                issues.append("unresolved or conflicting installed owner")
            if item["sha256"] != shared["sha256"] or item["size"] != shared["size"]:
                issues.append("object digest or size mismatch")
            if real != shared["installed_path"]:
                issues.append("wrong real path")
            links = item.get("symlinks", [])
            if aliases.get(path) != {"path": path, "symlinks": links, "response_file": response}:
                issues.append("unverified path, symlinks or input group")
            elif any(paths.get(link["link"], CPV) != CPV for link in links):
                issues.append("conflicting installed symlink owner")
            yield {
                "path": path,
                "real": real,
                "sha256": item["sha256"],
                "size": item["size"],
                "symlinks": links,
                "group": group,
                "index": index,
                "proposed_owner": proposed,
                "issues": issues,
                "store_checked": False,
            }


def verify_store(store, shared):
    digest, size = shared["sha256"], shared["size"]
    path = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    blob = validate.decode_member(path.read_bytes(), size)
    require(len(blob) == size and sha(blob) == digest, "private store mismatch")


def bind(captures, draft, candidates, work, store=None):
    owner, mapping = recovered(work.resolve(strict=True))
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected shared store")
    raw, csv_data = draft.read_bytes(), candidates.read_bytes()
    selected, draft = selection(csv_data), parse(raw)
    complete = check_draft(captures, draft, selected)
    shared, base = mapping["shared"], mapping["installed"]["base"]
    uses, targets, verified = [], {}, set()
    for target in sorted(selected):
        root = captures / target.replace("/", "__")
        package = draft["packages"][target]
        paths, installed = metadata(root, target, package)
        records = {}
        info = {k: package[k] for k in ("installed_sha256", "effective_sha256")}
        info.update(records=records, installed={})
        targets[target] = info
        objects = store or root / "store"
        for name, identity in sorted(selected[target].items()):
            cid, digest, output = identity
            rec, case = record(root, target, package, name, identity)
            records[digest] = {"case_id": cid, "record": name, "output": output}
            for row in observations(rec, case, shared, paths):
                if CPV not in info["installed"]:
                    info["installed"][CPV] = build_evidence(installed, base)
                build = info["installed"][CPV]
                row.update(
                    target=target,
                    capture_sha256=digest,
                    installed_restrict=build["flags"].get("RESTRICT"),
                )
                row["issues"].extend(build["issues"])
                if CPV in draft["packages"]:
                    row["issues"].append("owner is also a draft target")
                if shared["sha256"] not in draft["release_matches"]:
                    row["issues"].append("missing release match")
                if not row["issues"] and (store is not None or os.path.lexists(objects)):
                    if objects not in verified:
                        verify_store(objects, shared)
                        verified.add(objects)
                    row["store_checked"] = True
                uses.append(row)

    gaps = sorted({issue for row in uses for issue in row["issues"]})
    owners = {}
    if not uses:
        gaps.append("No selected libmnl input.")
    elif gaps:
        gaps.insert(0, "Withheld for the entire selection.")
    else:
        if any(
            len(t["installed"][CPV]["hashes"]) < len(HASHES)
            for t in targets.values()
            if CPV in t["installed"]
        ):
            gaps.append(
                "Missing private ebuild or environment hash. Check build history separately."
            )
        if any(row["installed_restrict"] is None for row in uses):
            del owner["restrict"]
            gaps.append("Unknown installed RESTRICT. Verify independently before supplying it.")
        if any(not row["store_checked"] for row in uses):
            gaps.append("Private store absent. Verify the recorded bytes independently.")
        owner["exceptions"].extend(gaps)
        owners[CPV] = owner
    return {
        "owners": owners,
        "review_required": True,
        "gaps": {CPV: gaps},
        "uses": {CPV: uses},
        "targets": targets,
        "draft_sha256": sha(raw),
        "candidates_sha256": sha(csv_data),
        "snapshot_checked": complete,
        "evidence_sha256": EVIDENCE,
        "base_tar_sha256": mapping["pins"]["base_tar_sha256"],
        "reference": {CPV: base},
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("work", "captures", "draft", "candidates", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--store", type=Path, help="shared store instead of per-target stores")
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        with open(
            args.out, "x", encoding="utf-8", opener=lambda p, flags: os.open(p, flags, 0o600)
        ) as f:
            json.dump(result, f, sort_keys=True, indent=2)
            f.write("\n")
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))
    if not result["owners"] or any(
        not row["store_checked"] or row["installed_restrict"] is None for row in result["uses"][CPV]
    ):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
