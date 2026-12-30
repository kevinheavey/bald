# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow==27.0.0", "zstandard==0.26.0"]
# ///
"""Join private consumer captures to verified W36Nxml evidence. See README.md."""

import argparse
import csv
import io
import json
import os
import re
from pathlib import Path

import zstandard
from nxml_inputs import CPV, LIB, LIB_SHA, REAL, parse, require, sha, unique, validate

# nxml_inputs adds the checkout's debug directory to sys.path.
# isort: split
import check_capture
import review_notices
import review_owners
from pilot.wave32part05 import bind_captures as part05

RELEASE_SHA = "f9475df344e5f0f7bec8cc9f9accdad29c3c6a84406502a8f36ae6a0cf1e425e"
# Exact additional spelling observed in both offline GNU ld rebuilds.
GCC = "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnxml.so"


def recovered(work):
    work = work.resolve(strict=True)
    release = part05.checked(work / "release.json", RELEASE_SHA)
    [recipe] = part05.checked(work / "base-recipes.json", release["base_recipes_sha256"])
    evidence = part05.checked(work / "evidence.json", release["evidence_sha256"])
    owner = evidence["owners"][CPV]
    for item in [*owner["upstream"], *owner["texts"].values(), release["comparison_only"]]:
        check_capture.regular(work, item["path"])
        review_notices.checked(work, item["path"], item["sha256"])
    reference = dict(
        recipe, gpkg_sha256=release["dependency"]["gpkg_sha256"], input=release["uses"][0]["input"]
    )
    return owner, reference


def selection(data):
    reader = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(reader, None) == part05.HEADER, "expected " + ",".join(part05.HEADER))
    result, ids, digests = {}, set(), set()
    for row in reader:
        label = f"candidates line {reader.line_num}"
        require(len(row) == 5, f"{label}: wrong field count")
        cpv, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(cpv)
            and re.fullmatch("[a-f0-9]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and validate.string(output),
            f"{label}: invalid selection",
        )
        group = result.setdefault(cpv, {})
        require(
            cid not in ids and digest not in digests and name not in group,
            f"{label}: duplicate selection",
        )
        ids.add(cid)
        digests.add(digest)
        group[name] = (cid, digest, output)
    require(result, "empty selection")
    unique((cpv.replace("/", "__"), cpv) for cpv in result)
    return result


def check_draft(root, selected, draft):
    require(selected.keys() <= draft["packages"].keys(), "unknown consumer")
    for target in selected:
        folder = part05.capture_dir(root, target)
        require(check_capture.regular(folder, "status").read_text().strip() == "0", "failed build")
    fresh, inventory = review_owners.scan(root, selected)
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(d) for d in matches)
        and review_owners.SHA.fullmatch(draft["snapshot"]),
        "invalid draft hashes",
    )
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited ownership draft")
        return True
    # Unselected packages need not be available. Check every selected
    # candidate, exclusion and owner observation, but do not attest the batch.
    for target, package in fresh["packages"].items():
        require(package == draft["packages"][target], f"stale package: {target}")
    for cpv, owner in fresh["owners"].items():
        old = draft["owners"][cpv]
        observed = {t: v for t, v in old["observations"].items() if t in selected}
        require(dict(old, observations=observed) == owner, f"stale owner: {cpv}")
    return False


def consumer(folder, target, package):
    flags = part05.checked(folder / "effective.json", package["effective_sha256"])
    installed = part05.checked(folder / "records/installed.json", package["installed_sha256"])
    category, pf = target.split("/")
    identity = {"cpv": target, "CPV": target, "CATEGORY": category, "PF": pf, "target": target}
    require(
        installed["target"] == target and all(flags.get(k, v) == v for k, v in identity.items()),
        f"consumer identity: {target}",
    )
    require(
        validate.string(flags["LICENSE"])
        and not review_owners.terms(flags)["blocked"]
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("RESTRICT", "USE")),
        f"blocked or missing consumer terms: {target}",
    )
    for field in ("CFLAGS", "CXXFLAGS"):
        words = flags[field].split()
        require(
            [w for w in words if w.startswith("-O")][-1:] == ["-O0"]
            and [w for w in words if re.fullmatch("-g(?:gdb)?[0-3]?", w)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"{target}: invalid debug {field}",
        )
    packages = unique((row["cpv"], row) for row in installed["packages"])
    return installed["input_owners"], packages.get(CPV, {})


def selected_record(folder, target, name, identity, package):
    cid, digest, output = identity
    rec = part05.checked(folder / "records/links-bfd" / name, digest)
    case = package["candidates"].get(digest)
    require(
        case and (case["record"], case["case_id"], case["output"]) == (name, cid, output),
        f"{target}: missing or mismatched candidate {name}",
    )
    part05.check_identity(rec, target, cid)
    require(
        validate.string(rec["argv0"])
        and all(validate.string(a) for a in rec["args"])
        and rec.get("configuration", "debug") == "debug"
        and rec.get("cp", package["cp"]) == package["cp"]
        and check_capture.classify(rec, target) is None,
        f"{target}: invalid link",
    )
    responses = [a[1:] for a in rec["args"] if a.startswith("@") and len(a) > 1]
    require(
        responses == [i["path"] for i in rec.get("response_files", [])],
        f"{target}: response files differ from arguments",
    )
    return rec, case


def check_build(installed, reference):
    flags = reference["flags"]
    observed = {k: installed[k] for k in (*flags, "RESTRICT") if k in installed}
    issues = [
        f"missing or conflicting installed {k}" for k, v in flags.items() if observed.get(k) != v
    ]
    if observed.get("RESTRICT", "") != "":
        issues.append("conflicting installed RESTRICT")
    hashes = {}
    # A VDB environment can be rewritten on merge. A different hash requires
    # separate evidence and is not interchangeable with the GPKG reference.
    for key in ("ebuild_sha256", "build_environment_sha256", "environment_sha256", "gpkg_sha256"):
        if key in installed:
            hashes[key] = installed[key]
            expected = "build_environment_sha256" if key == "environment_sha256" else key
            if hashes[key] != reference[expected]:
                issues.append(f"unmatched {key}")
    return {"flags": observed, "hashes": hashes, "issues": issues}


def check_store(store, ref):
    digest = ref["sha256"]
    path = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    raw = validate.decode_member(path.read_bytes(), ref["size"])
    require(len(raw) == ref["size"] and sha(raw) == digest, "private store mismatch")


def observations(target, digest, rec, case, paths, expected):
    for group in ("inputs", "response_files"):
        for index, item in enumerate(rec.get(group, [])):
            path, real = item["path"], item.get("real")
            require(
                "error" not in item
                and type(item["size"]) is int
                and item.get("response_file", group == "response_files")
                is (group == "response_files")
                and item.get("real_path", real) == real,
                "inconsistent input metadata",
            )
            proposed = case["input_owners"][path]
            proof = case["evidence"][path]
            # A conflicting claim must not make an otherwise recognizable
            # occurrence disappear. None of these leads alone is a match.
            claims = (proposed, item.get("owner"), *proof.values())
            links = item.get("symlinks", [])
            names = {path, real, *(link["link"] for link in links)}
            if not (
                item["sha256"] == LIB_SHA
                or names & {GCC, LIB, LIB + ".0", REAL}
                or any(
                    isinstance(c, str)
                    and review_notices.CPV.fullmatch(c)
                    and review_owners.cp(c) == "net-libs/libnxml"
                    for c in claims
                )
            ):
                continue
            issues = []
            if path not in (GCC, LIB) or real != REAL or links != expected["symlinks"]:
                issues.append("unverified path, real path or symlink chain")
            if item["sha256"] != LIB_SHA or item["size"] != expected["size"]:
                issues.append("wrong object digest or size")
            if group != "inputs":
                issues.append("library recorded as a response file")
            if (
                proposed != CPV
                or item.get("owner", CPV) != CPV
                or paths.get(REAL) != CPV
                or any(paths.get(p, CPV) != CPV for p in (path, LIB))
            ):
                issues.append("unresolved or conflicting installed owner")
            yield {
                "target": target,
                "capture_sha256": digest,
                "group": group,
                "index": index,
                "path": path,
                "real": real,
                "symlinks": links,
                "sha256": item["sha256"],
                "size": item["size"],
                "proposed_owner": proposed,
                "evidence": proof,
                "store_checked": False,
                "issues": issues,
            }


def bind(captures, draft, candidates, work, store=None):
    owner, reference = recovered(work)
    root = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected a shared store directory")
    raw = part05.regular(draft).read_bytes()
    csv_data = part05.regular(candidates).read_bytes()
    draft = parse(raw)
    selected = selection(csv_data)
    full = check_draft(root, selected, draft)
    targets, uses, verified = {}, [], set()
    for target in sorted(selected):
        folder = root / target.replace("/", "__")
        package = draft["packages"][target]
        paths, installed = consumer(folder, target, package)
        build = check_build(installed, reference)
        objects = store or folder / "store"
        if store is None and not objects.exists() and not objects.is_symlink():
            objects = None
        records = {}
        used = False
        for name, identity in sorted(selected[target].items()):
            rec, case = selected_record(folder, target, name, identity, package)
            cid, digest, output = identity
            records[digest] = {"record": name, "case_id": cid, "output": output}
            for row in observations(target, digest, rec, case, paths, reference["input"]):
                used = True
                row["issues"].extend(build["issues"])
                row["installed_restrict"] = build["flags"].get("RESTRICT")
                if CPV in draft["packages"]:
                    row["issues"].append("owner is also a draft target")
                if LIB_SHA not in draft["release_matches"]:
                    row["issues"].append("missing release match")
                if not row["issues"] and objects is not None:
                    if objects not in verified:
                        check_store(objects, reference["input"])
                        verified.add(objects)
                    row["store_checked"] = True
                uses.append(row)
        targets[target] = {
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "records": records,
            "installed": {CPV: build} if used else {},
        }

    conflicts = sorted({issue for row in uses for issue in row["issues"]})
    owners = {}
    if not uses:
        gaps = ["No selected libnxml use."]
    elif conflicts:
        gaps = ["Withheld across the selection.", *conflicts]
    else:
        gaps = list(owner["exceptions"])
        if any(row["installed_restrict"] is None for row in uses):
            owner.pop("restrict")
            gaps.append("Missing private RESTRICT. Check independently before supplying it.")
        if not all(row["store_checked"] for row in uses):
            gaps.append("Private store absent. Only metadata matched for those uses.")
        gaps.append(
            "Confirm installed ebuild and environment independently. Portage can "
            "rewrite the environment on merge. Reference digests describe the GPKG."
        )
        owners[CPV] = dict(owner, exceptions=gaps, redistributable=False)
    return {
        "review_required": True,
        "owners": owners,
        "gaps": {CPV: gaps},
        "targets": targets,
        "uses": {CPV: uses},
        "reference": {CPV: reference},
        "snapshot_checked": full,
        "release_sha256": RELEASE_SHA,
        "draft_sha256": sha(raw),
        "candidates_sha256": sha(csv_data),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key in ("work", "captures", "draft", "candidates", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument(
        "--store", type=Path, help="require this shared store instead of per-target stores"
    )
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
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))
    return int(
        not result["owners"]
        or any(
            row["installed_restrict"] is None or not row["store_checked"]
            for row in result["uses"][CPV]
        )
    )


if __name__ == "__main__":
    raise SystemExit(main())
