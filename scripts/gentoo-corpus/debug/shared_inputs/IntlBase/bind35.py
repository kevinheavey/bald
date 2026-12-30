"""Bind IntlBase notices to selected private GNU link inputs. See binding35.md."""

import argparse
import csv
import io
import json
import os
import posixpath
import re
import runpy
import sys
import tempfile
from pathlib import Path

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

import review_notices as notices
import review_owners as review
from check_capture import classify, regular
from review_owners import parse, require, sha, unique
from validate import decode_member

# isort: split
import intl_base as intl

output_path = runpy.run_path(str(Path(__file__).resolve().parents[3] / "ld-capture.py"))[
    "output_path"
]

# intl_base.py at 9e13ba7435. The evidence also pins the complete recipe array.
EVIDENCE = "3d60eb65518ac11e29b697ab39065e03c41f76f4caa8aea940b96f135577c685"
RECIPES = "5ca3891f4ee0448bf4cb2995b88b9341ed4e7d32fa108366669a1ebf6e0b3cd9"
# Additional collect.py fields from var/db/pkg/<cpv> in the same verified base.
BUILDS = {
    intl.IDN: {"BUILD_ID": "1", "BUILD_TIME": "1746348819", "SLOT": "0/2"},
    intl.UNI: {"BUILD_ID": "1", "BUILD_TIME": "1783271935", "SLOT": "0/5"},
}
COLUMNS = ["cpv", "case_id", "capture_sha256", "record", "output"]
GCC_LIB64 = "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/"


def pinned(work):
    def read(name, digest):
        regular(work, name)
        return parse(notices.checked(work, name, digest))

    evidence = read("base-evidence.json", EVIDENCE)
    require(evidence["base_recipes_sha256"] == RECIPES, "recipe pin mismatch")
    recipes = unique((r["cpv"], r) for r in read("base-recipes.json", RECIPES))
    paths = {
        name: entry
        for name, entry in evidence["installed_paths"].items()
        if entry["owner"] in BUILDS
    }
    return evidence, recipes, paths


def selection(data):
    reader = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(reader, None) == COLUMNS, "expected " + ",".join(COLUMNS))
    targets, ids, digests = {}, set(), set()
    for fields in reader:
        require(len(fields) == len(COLUMNS), f"invalid CSV row {reader.line_num}")
        target, case, digest, name, output = fields
        require(
            notices.CPV.fullmatch(target)
            and re.fullmatch("[0-9a-f]{24}", case)
            and review.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and output
            and "\0" not in output,
            f"invalid selection at row {reader.line_num}",
        )
        require(case not in ids and digest not in digests, "duplicate selection")
        ids.add(case)
        digests.add(digest)
        targets.setdefault(target, {})[digest] = (case, name, output)
    require(targets, "empty selection")
    unique((target.replace("/", "__"), target) for target in targets)
    return targets


def rescan(root, selected, draft):
    """Rederive candidates and observations without reading other targets."""
    require(selected.keys() <= draft["packages"].keys(), "unknown selected target")
    release = draft["release_matches"]
    require(
        isinstance(release, list)
        and all(review.SHA.fullmatch(h) for h in release)
        and sorted(set(release)) == release,
        "invalid release matches",
    )
    for target in selected:
        folder = root / target.replace("/", "__")
        for name in ("effective.json", "records/installed.json"):
            regular(folder, name)
        links = folder / "records/links-bfd"
        require(links.resolve(strict=True) == links, "unsafe links directory")
        for path in links.glob("*.json"):
            regular(links, path.name)

    fresh, inventory = review.scan(root, selected)
    for target, package in fresh["packages"].items():
        require(package == draft["packages"][target], f"{target}: stale or edited draft")
    for owner, entry in fresh["owners"].items():
        original = draft["owners"][owner]
        subset = {t: original["observations"][t] for t in entry["observations"]}
        require(
            dict(original, observations=subset) == entry,
            f"{owner}: inconsistent owner draft",
        )
    require(review.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    whole = selected.keys() == draft["packages"].keys()
    if whole:
        fresh["release_matches"] = draft["release_matches"]
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(
            body == fresh
            and sha(json.dumps([body, inventory], sort_keys=True).encode()) == draft["snapshot"],
            "draft snapshot mismatch",
        )
    return whole


def metadata(folder, target, package):
    def read(name, key):
        data = regular(folder, name).read_bytes()
        require(sha(data) == package[key], f"{target}: changed {name}")
        return parse(data)

    status = regular(folder, "status").read_bytes()
    require(status.strip() == b"0", f"{target}: failed build")
    flags = read("effective.json", "effective_sha256")
    require(flags.get("cpv", target) == target, "effective CPV mismatch")
    require(
        all(isinstance(flags[k], str) for k in ("LICENSE", "USE", "RESTRICT"))
        and flags["LICENSE"].strip()
        and not review.terms(flags)["blocked"],
        f"{target}: incomplete or restricted target",
    )
    for key in ("CFLAGS", "CXXFLAGS"):
        tokens = flags[key].split()
        require(
            [t for t in tokens if t.startswith("-O")] == ["-O0"]
            and "-g" in tokens
            and "-g0" not in tokens,
            f"{target}: expected debug {key}",
        )
    installed = read("records/installed.json", "installed_sha256")
    require(installed["target"] == target, "installed target mismatch")
    rows = unique((p["cpv"], p) for p in installed["packages"])
    return rows, installed["input_owners"], sha(status)


def link(folder, target, digest, identity, package):
    case, name, output = identity
    require(digest in package["candidates"], f"{target}: capture absent from draft candidates")
    candidate = package["candidates"][digest]
    require(
        (candidate["case_id"], candidate["record"], candidate["output"]) == identity,
        f"{target}: candidate identity mismatch",
    )
    data = regular(folder, "records/links-bfd/" + name).read_bytes()
    require(sha(data) == digest, f"{target}: capture SHA-256 mismatch")
    record = parse(data)
    issue = classify(record, target)
    require(not issue, f"{target}: {issue}")
    args = record["args"]
    require(
        record.get("case_id", case) == case
        and record.get("target", target) == target
        and record.get("cp", package["cp"]) == package["cp"]
        and record["output"] == output
        and type(record["output_size"]) is int
        and isinstance(args, list)
        and args
        and record["argv0"]
        and all(
            isinstance(s, str) and "\0" not in s
            for s in (record["argv0"], record["cwd"], *args, *record.get("env", {}).values())
        ),
        f"{target}: inconsistent link identity",
    )
    # ld-capture records each top-level @ argument in order, including repeats.
    responses = [arg[1:] for arg in args if arg.startswith("@") and len(arg) > 1]
    require(
        responses == [i["path"] for i in record.get("response_files", [])],
        f"{target}: inconsistent response files",
    )
    if not responses:
        require(output_path(args) == output, f"{target}: conflicting output argument")
    return record, candidate["input_owners"]


def library(item, owner, claims, paths):
    """Only follow the known guest routes. Never resolve a capture on the host."""
    path = item["path"]
    name = "/" + path.lstrip("/") if path.startswith("/") else path
    links = []
    if name.startswith(GCC_LIB64):
        name = "/usr/lib64/" + name.removeprefix(GCC_LIB64)
    elif name.startswith("/lib64/"):
        links.append({"link": "/lib64", "target": "usr/lib64"})
        name = "/usr" + name
    real = item.get("real", path)
    if (
        owner not in BUILDS
        and item.get("owner") not in BUILDS
        and claims.get(path) not in BUILDS
        and claims.get(real) not in BUILDS
        and name not in paths
        and real not in paths
    ):
        return None
    require(name in paths, f"unsupported installed path {path!r}")
    entry = paths[name]
    resolved = entry["resolved"]
    if name != resolved:
        links.append({"link": name, "target": posixpath.basename(resolved)})
    observed = {p: claims[p] for p in (path, name, resolved) if p in claims}
    require(
        owner == entry["owner"] == item.get("owner", owner)
        and observed
        and all(value == owner for value in observed.values()),
        f"conflicting or missing owner for {path!r}",
    )
    require(
        real == resolved
        and item.get("real_path", real) == real
        and item.get("symlinks", []) == links,
        f"real path or symlink mismatch for {path!r}",
    )
    require(
        "error" not in item
        and type(item["size"]) is int
        and item["size"] == entry["size"]
        and item["sha256"] == entry["sha256"],
        f"input size or SHA-256 mismatch for {path!r}",
    )
    return {
        "path": path,
        "installed_path": name,
        "real": resolved,
        "symlinks": links,
        "sha256": entry["sha256"],
        "size": entry["size"],
        "claims": observed,
    }


def installed_build(owner, row, recipe, evidence):
    """Compare the installed dependency, never the target's compile flags."""
    expected = {**recipe["flags"], **BUILDS[owner], "CHOST": "x86_64-pc-linux-gnu"}
    for key, value in expected.items():
        require(row.get(key) == value, f"{owner}: missing or conflicting {key}")
    # collect.py normally omits the three digests. Check any extra evidence.
    corroboration = {
        "ebuild_sha256": recipe["ebuild_sha256"],
        "build_environment_sha256": recipe["build_environment_sha256"],
        "contents_sha256": evidence["builds"][owner]["contents_sha256"],
        "EAPI": "8",
        "repository": "gentoo",
        "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs",
    }
    for key, value in corroboration.items():
        require(row.get(key, value) == value, f"{owner}: conflicting {key}")
    info = evidence["owners"][owner]
    require(
        row["LICENSE"] == info["license"]
        and ("RESTRICT" not in row or row["RESTRICT"] == info["restrict"]),
        f"{owner}: conflicting LICENSE or RESTRICT",
    )
    observed = {k: row[k] for k in expected | corroboration if k in row}
    return dict(observed, RESTRICT=row.get("RESTRICT"))


def check_store(store, use):
    digest, size = use["sha256"], use["size"]
    path = regular(store, f"{digest[:2]}/{digest}.zst")
    require(path.stat().st_size <= 16 << 20, "oversized stored library")
    blob = path.read_bytes()
    data = decode_member(blob, size)
    require(len(data) == size and sha(data) == digest, "stored library mismatch")
    return sha(blob)


def matches(record, mapping, claims, paths):
    """Check every occurrence, including repeated paths collapsed by the draft."""
    for group in ("inputs", "response_files"):
        for index, item in enumerate(record.get(group, [])):
            owner = mapping[item["path"]]
            use = library(item, owner, claims, paths)
            if use is not None:
                response = group == "response_files"
                require(item.get("response_file", response) is response, "conflicting input group")
                yield owner, dict(use, group=group, index=index)


def collect(root, selected, draft, evidence, recipes, paths, store):
    bindings, unmatched = {}, []
    gaps = {owner: [] for owner in BUILDS}
    for target, rows in sorted(selected.items()):
        folder = root / target.replace("/", "__")
        package = draft["packages"][target]
        installed, claims, status = metadata(folder, target, package)
        used = {}
        for digest, identity in sorted(rows.items()):
            record, mapping = link(folder, target, digest, identity, package)
            hits = list(matches(record, mapping, claims, paths))
            if not hits:
                unmatched.append({"target": target, "capture_sha256": digest})
            for owner, use in hits:
                use.update(
                    target=target,
                    capture_sha256=digest,
                    case_id=identity[0],
                    record=identity[1],
                    output=identity[2],
                    output_sha256=record["output_sha256"],
                )
                used.setdefault(owner, []).append(use)

        # All three spellings of each installed library pin the same object.
        # Check the installed build and stored bytes once per target and owner.
        for owner, uses in used.items():
            require(owner not in draft["packages"], f"target as installed owner: {owner}")
            require(uses[0]["sha256"] in draft["release_matches"], "missing release match")
            flags = installed_build(owner, installed[owner], recipes[owner], evidence)
            require(
                draft["owners"][owner]["license"] == flags["LICENSE"],
                f"{owner}: conflicting draft LICENSE",
            )
            if flags["RESTRICT"] is None:
                gaps[owner].append(
                    f"{target}: installed.json omits RESTRICT. Verify the empty "
                    "declaration from the pinned build environment independently."
                )
            local = store or folder / "store"
            compressed = None
            if store or os.path.lexists(local):
                compressed = check_store(local, uses[0])
            else:
                gaps[owner].append(
                    f"{target}: no capture store. Only recorded size and SHA-256 checked."
                )
            binding = bindings.setdefault(owner, {"observations": {}, "uses": []})
            binding["observations"][target] = {
                "installed_sha256": package["installed_sha256"],
                "effective_sha256": package["effective_sha256"],
                "status_sha256": status,
                "installed": flags,
                "stored_zst_sha256": compressed,
            }
            binding["uses"].extend(uses)

    for owner in BUILDS:
        if owner not in bindings:
            gaps[owner].append("No matching input in the selected records.")
            continue
        bindings[owner]["build"] = evidence["builds"][owner]
        bindings[owner]["restrict_source"] = "pinned VDB environment.bz2"
        gaps[owner].extend(g for g in evidence["gaps"] if g.startswith(owner + ":"))
        gaps[owner].extend(evidence["owners"][owner]["exceptions"])
    return bindings, gaps, unmatched


def write_supplement(out, supplement, recipes, gaps):
    def encode(value):
        return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()

    files = {"base-recipes.json": encode(recipes), "gaps.json": encode(gaps)}
    supplement["private_files_sha256"] = {name: sha(data) for name, data in files.items()}
    files["evidence.json"] = encode(supplement)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        for name, data in files.items():
            (Path(tmp) / name).write_bytes(data)
        require(not os.path.lexists(out), "destination exists")
        Path(tmp).rename(out)


def bind(args):
    work = args.work.resolve(strict=True)
    root = args.captures.resolve(strict=True)
    store = args.store.resolve(strict=True) if args.store else None
    out = args.out
    require(not os.path.lexists(out), "destination exists")
    for folder in (work, root, store):
        if folder:
            require(not out.resolve().is_relative_to(folder), "output inside inputs")
    evidence, recipes, paths = pinned(work)
    data, csv_data = args.draft.read_bytes(), args.candidates.read_bytes()
    draft, selected = parse(data), selection(csv_data)
    whole = rescan(root, selected, draft)
    bindings, gaps, unmatched = collect(root, selected, draft, evidence, recipes, paths, store)

    owners = {}
    for owner in sorted(bindings):
        info = evidence["owners"][owner]
        for item in [*info["upstream"], *info["texts"].values()]:
            regular(work, item["path"])
            notices.checked(work, item["path"], item["sha256"])
        owners[owner] = dict(info, redistributable=False)

    issues = [
        "Only selected IntlBase inputs checked. Review target and other owners separately.",
        (
            "Check assignment, corresponding sources, historical eclasses, file-specific "
            "attribution, exceptions and restrictions. No build replay or rights review."
        ),
        "Check the release intersection separately against the root index.",
        "Response files are never expanded. Verify their contents and output options separately.",
        (
            "The pinned ebuild, saved environment and CONTENTS hashes describe the base. "
            "The standard capture inventory lacks those three hashes."
        ),
    ]
    if not whole:
        issues.append("Partial batch. Whole-draft snapshot not checked.")
    pins = {k: v for k, v in evidence.items() if k.endswith("_sha256")}
    supplement = {
        "review_required": True,
        "owners": owners,
        "bindings": bindings,
        "revision": evidence["revision"],
        "part": evidence["part"],
        "sources": evidence["sources"],
        "pins": dict(pins, base_evidence_sha256=EVIDENCE),
        "draft_sha256": sha(data),
        "candidates_sha256": sha(csv_data),
        "snapshot_checked": whole,
    }
    report = {"review_required": True, "issues": issues, "owners": gaps, "unmatched": unmatched}
    write_supplement(out, supplement, [recipes[owner] for owner in owners], report)
    return bool(bindings)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="intl_base.py output")
    parser.add_argument("--draft", type=Path, required=True, help="unedited review_owners.py JSON")
    parser.add_argument(
        "--candidates", type=Path, required=True, help="CSV with " + ",".join(COLUMNS)
    )
    parser.add_argument(
        "--captures", type=Path, required=True, help="completed recaptured directory"
    )
    parser.add_argument(
        "--store", type=Path, help="shared object store instead of per-target stores"
    )
    parser.add_argument("--out", type=Path, required=True, help="new private directory")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        return 0 if bind(args) else 1
    except (
        ValueError,
        OSError,
        KeyError,
        TypeError,
        AttributeError,
        csv.Error,
        RuntimeError,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
