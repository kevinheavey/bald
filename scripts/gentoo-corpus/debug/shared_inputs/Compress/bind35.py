# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Join selected private GNU link inputs to the pinned Compress notice drafts."""

import argparse
import csv
import io
import json
import posixpath
import re
import runpy
import sys
import tempfile
from pathlib import Path

import extract
import zstandard

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import review_notices as notices
import review_owners as review
import validate
from review_owners import parse, require, sha

output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]

# Exact outputs of extract.py. These also pin the installed recipes, source
# archive identities, object locations, raw path counts and all notice hashes.
EVIDENCE = "8ded47e520bbe8d1fb980f8ae48a4f03d580763d30c9ff0fa7251c0a3e2c0536"
RECIPES = "716ce80b3020dd9500e9e6c2665d9931abdabcfaa5ad2d41e78e1539064b157d"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]

# collect.py fields beyond the recipe, from the pinned GPKG and base VDB.
# BINPKGMD5 is a Portage identifier. Object integrity uses SHA-256 throughout.
BUILD = {
    extract.LZ4: {
        "BUILD_ID": "2",
        "BUILD_TIME": "1796721136",
        "BINPKGMD5": "4013d9eed340757a05f4b35101d35adb",
        "SLOT": "0/1.10.0-meson",
        "CHOST": "x86_64-pc-linux-gnu",
        "repository": "gentoo",
        "EAPI": "8",
        "LDFLAGS": (
            "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs"
            " -g -Werror=odr -Werror=lto-type-mismatch -Werror=strict-aliasing"
        ),
    },
    extract.ZSTD: {
        "BUILD_ID": "1",
        "BUILD_TIME": "1795972454",
        "BINPKGMD5": "f3d698b537a87d23794461d07009f777",
        "SLOT": "0/1",
        "CHOST": "x86_64-pc-linux-gnu",
        "repository": "gentoo",
        "EAPI": "8",
        "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs",
    },
}


def checked(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {name}")
    return parse(raw)


def public(work):
    evidence = checked(work, "evidence.json", EVIDENCE)
    rows = checked(work, "base-recipes.json", RECIPES)
    for owner in evidence["owners"].values():
        for item in [*owner["upstream"], *owner["texts"].values()]:
            check_capture.regular(work, item["path"])
            notices.checked(work, item["path"], item["sha256"])
    return evidence, {row["cpv"]: row for row in rows}


def selection(raw):
    reader = csv.reader(io.StringIO(raw.decode("utf-8"), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    targets, cases, digests, files = {}, set(), set(), set()
    for row in reader:
        label = f"candidates line {reader.line_num}"
        require(len(row) == len(HEADER), f"{label}: expected five fields")
        cpv, case, digest, name, output = row
        require(
            notices.CPV.fullmatch(cpv)
            and re.fullmatch("[0-9a-f]{24}", case)
            and review.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and output
            and "\0" not in output,
            f"{label}: invalid selection",
        )
        require(
            case not in cases and digest not in digests and (cpv, name) not in files,
            f"{label}: duplicate selection",
        )
        cases.add(case)
        digests.add(digest)
        files.add((cpv, name))
        targets.setdefault(cpv, {})[digest] = {
            "case_id": case,
            "record": name,
            "output": output,
        }
    require(targets, "empty selection")
    review.unique((cpv.replace("/", "__"), cpv) for cpv in targets)
    return targets


def rescan(root, draft, targets):
    """Check only selected target directories, including any probes read by scan."""
    require(targets.keys() <= draft["packages"].keys(), "target missing from draft")
    for cpv in targets:
        folder = root / cpv.replace("/", "__")
        for name in ("effective.json", "records/installed.json", "status"):
            check_capture.regular(folder, name)
        require(
            (folder / "status").read_bytes().strip() == b"0", f"{cpv}: failed build"
        )
        links = folder / "records/links-bfd"
        require(
            links.resolve(strict=True) == links and links.is_dir(),
            "unsafe links directory",
        )
        for path in links.glob("*.json"):
            check_capture.regular(links, path.name)

    fresh, inventory = review.scan(root, targets)
    for cpv, selected in targets.items():
        package = draft["packages"][cpv]
        actual = fresh["packages"][cpv]
        for key in ("cp", "installed_sha256", "effective_sha256", "approved"):
            require(package[key] == actual[key], f"{cpv}: changed {key}")
        used = {cpv}
        for digest, identity in selected.items():
            case = actual["candidates"].get(digest)
            require(
                case
                and case == package["candidates"].get(digest)
                and all(case[k] == v for k, v in identity.items()),
                f"{cpv}: stale or invalid candidate {digest}",
            )
            used.update(o for o in case["input_owners"].values() if o is not None)
        for owner in used:
            entry = draft["owners"][owner]
            current = fresh["owners"][owner]
            # scan() takes the summary license from the first target. It
            # can precede the selected subset. Check this target separately.
            observed = entry["observations"]
            require(
                notices.CPV.fullmatch(owner)
                and observed.keys() <= draft["packages"].keys()
                and observed[cpv] == current["observations"][cpv]
                and entry
                == dict(
                    current,
                    observations=observed,
                    license=observed[min(observed)]["license"],
                ),
                f"{cpv}: stale or reviewed owner {owner}",
            )

    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review.SHA.fullmatch(s) for s in matches),
        "invalid release matches",
    )
    require(review.SHA.fullmatch(draft["snapshot"]), "invalid snapshot")
    # The snapshot includes even unused installed packages in other targets.
    complete = targets.keys() == draft["packages"].keys()
    if complete:
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(draft == fresh, "stale ownership snapshot")
    return fresh["packages"], complete


def chain(path, ref):
    """Replay only the pinned spellings. Expand merged-/usr before '..'."""
    links = []
    for link in validate.ROOT_LINKS:
        if path.startswith(link["link"] + "/"):
            links.append(link)
            path = "/" + link["target"] + path.removeprefix(link["link"])
            break
    path = posixpath.normpath("/" + path.lstrip("/"))
    while path in ref["symlinks"]:
        target = ref["symlinks"][path]
        links.append({"link": path, "target": target})
        path = posixpath.join(posixpath.dirname(path), target)
    require(path == ref["real_path"], "inconsistent pinned alias")
    return links


def verify_store(store, ref):
    digest, size = ref["sha256"], ref["size"]
    path = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    # The collector may compress chunks independently. As in shard validation,
    # check every frame, even after reading the expected number of bytes.
    require(path.stat().st_size <= 16 << 20, "oversized store object")
    data = validate.decode_member(path.read_bytes(), size)
    require(len(data) == size and sha(data) == digest, f"store mismatch: {digest}")


def observe(owner, ref, item, proposed, installed, group):
    """Return a possible use, including contradictions. No single hint suffices."""
    path = item["path"]
    names = {ref["real_path"], *ref["symlinks"], *ref["path_counts"]}
    claimed = {
        proposed,
        item.get("owner"),
        installed.get(path),
        installed.get(item.get("real")),
    }
    if (
        path not in names
        and item.get("real") not in names
        and item.get("real_path") not in names
        and item["sha256"] != ref["sha256"]
        and not any(c and review.cp(c) == review.cp(owner) for c in claimed)
    ):
        return None
    fields = ("path", "real", "real_path", "sha256", "size", "symlinks", "owner")
    use = {k: item[k] for k in fields if k in item}
    claims = {
        p: installed[p]
        for p in (path, item.get("real"), ref["real_path"], *ref["symlinks"])
        if p in installed
    }
    issues = []
    if group != "inputs" or item.get("response_file", False) is not False:
        issues.append("response file cannot establish shared library use")
    if proposed != owner or item.get("owner", owner) != owner:
        issues.append("wrong or unresolved owner CPV")
    direct = path in claims or ref["real_path"] in claims
    if not direct or set(claims.values()) != {owner}:
        issues.append("missing or conflicting installed path ownership")
    if path not in ref["path_counts"]:
        issues.append("unlisted raw path")
    elif item.get("symlinks") != chain(path, ref):
        issues.append("symlink chain mismatch")
    real = item.get("real")
    if real != ref["real_path"] or item.get("real_path", real) != real:
        issues.append("real path mismatch")
    if item["sha256"] != ref["sha256"] or item["size"] != ref["size"]:
        issues.append("object SHA-256 or size mismatch")
    return dict(
        use,
        group=group,
        proposed_owner=proposed,
        installed_claims=claims,
        issues=issues,
    )


def cpv_matches(info, cpv):
    category, pf = cpv.split("/")
    values = {
        "cpv": cpv,
        "CPV": cpv,
        "cp": review.cp(cpv),
        "CATEGORY": category,
        "PF": pf,
    }
    return all(info.get(key, value) == value for key, value in values.items())


def build(owner, actual, expected):
    fields = expected["flags"]
    issues = []
    if not actual or not cpv_matches(actual, owner):
        issues.append("missing or conflicting installed CPV")
    for key, value in fields.items():
        if key not in actual:
            issues.append(f"missing {key}")
        elif actual[key] != value:
            issues.append(f"{key} mismatch")
    # collect.py does not normally include these hashes. If supplied, they
    # must agree with the pinned build too.
    extra = ("build_environment_sha256", "ebuild_sha256")
    for key in extra:
        if key in actual and actual[key] != expected[key]:
            issues.append(f"{key} mismatch")
    return {
        "installed": {k: actual[k] for k in (*fields, *extra) if k in actual},
        "issues": issues,
        "unverified": [key for key in extra if key not in actual],
        "store_verified": False,
    }


def inputs(folder, cpv, selected, package):
    for digest, identity in sorted(selected.items()):
        name = identity["record"]
        raw = checked(folder, "records/links-bfd/" + name, digest)
        reason = check_capture.classify(raw, cpv)
        require(not reason, f"{cpv} {name}: {reason}")
        case = package["candidates"][digest]
        args = raw["args"]
        require(
            cpv_matches(raw, cpv)
            and cpv_matches(raw.get("env", {}), cpv)
            and type(raw["output_size"]) is int
            and raw.get("case_id", case["case_id"]) == case["case_id"]
            and isinstance(args, list)
            and args
            and all(
                isinstance(a, str) and a and "\0" not in a
                for a in [raw["argv0"], raw["cwd"], raw["output"], *args]
            )
            and all(
                isinstance(v, str) and "\0" not in v
                for v in raw.get("env", {}).values()
            ),
            f"{cpv} {name}: invalid link identity",
        )
        # Compare top-level @arguments exactly as captured. Never expand
        # response paths against the machine running this join.
        responses = [a[1:] for a in args if a.startswith("@") and len(a) > 1]
        require(
            responses == [r["path"] for r in raw.get("response_files", [])],
            f"{cpv} {name}: inconsistent response files",
        )
        require(
            responses or output_path(args) == raw["output"],
            f"{cpv} {name}: inconsistent output",
        )
        for group in ("inputs", "response_files"):
            for index, item in enumerate(raw.get(group, [])):
                require(
                    type(item["size"]) is int
                    and "error" not in item
                    and "\0" not in item["path"],
                    "invalid input",
                )
                yield digest, group, index, item, case["input_owners"][item["path"]]


def collect(folder, cpv, selected, package, refs, report, store):
    effective = checked(folder, "effective.json", package["effective_sha256"])
    installed = checked(folder, "records/installed.json", package["installed_sha256"])
    require(
        isinstance(installed["input_owners"], dict),
        f"{cpv}: invalid installed owner map",
    )
    packages = review.unique((row["cpv"], row) for row in installed["packages"])
    require(
        cpv_matches(effective, cpv)
        and effective.get("target", cpv) == cpv
        and all(
            isinstance(effective.get(k), str) and "\0" not in effective[k]
            for k in ("LICENSE", "USE", "RESTRICT")
        )
        and effective["LICENSE"].strip()
        and not review.terms(effective)["blocked"],
        f"{cpv}: invalid effective CPV or terms",
    )
    report["targets"][cpv] = {
        "effective_sha256": package["effective_sha256"],
        "installed_sha256": package["installed_sha256"],
        "records": selected,
        "effective": {k: effective[k] for k in ("LICENSE", "USE", "RESTRICT")},
    }
    local = folder / "store"
    if store is None and (local.exists() or local.is_symlink()):
        store = local
    for digest, group, index, item, proposed in inputs(folder, cpv, selected, package):
        for owner, ref in refs.items():
            use = observe(owner, ref, item, proposed, installed["input_owners"], group)
            if use is None:
                continue
            row = report["owners"][owner]
            builds = row["builds"]
            if cpv not in builds:
                builds[cpv] = build(owner, packages.get(owner, {}), row["expected"])
            observed = builds[cpv]
            if (
                not use["issues"]
                and store is not None
                and not observed["store_verified"]
            ):
                verify_store(store, ref)
                observed["store_verified"] = True
            row["uses"].append(
                dict(use, target=cpv, capture_sha256=digest, index=index)
            )


def owner_report(owner, ref, recipe):
    return {
        "expected": {
            **{k: ref[k] for k in ("sha256", "real_path", "size", "container_sha256")},
            **{
                k: recipe[k]
                for k in ("location", "ebuild_sha256", "build_environment_sha256")
            },
            "flags": {**recipe["flags"], **BUILD[owner]},
        },
        "uses": [],
        "builds": {},
        "issues": [],
    }


def supplement(draft, source, recipes, report):
    """All uses must match before giving review_notices an owner-wide record."""
    owners, base = {}, []
    for owner, row in report["owners"].items():
        issues = row["issues"]
        if not row["uses"]:
            row["status"] = "unused"
            issues.append("no selected input for this owner")
            continue
        if owner in draft["packages"]:
            issues.append("owner is also a draft target")
        if (
            owner in draft["owners"]
            and draft["owners"][owner]["license"] != source["owners"][owner]["license"]
        ):
            issues.append("draft owner LICENSE differs from pinned terms")
        if row["expected"]["sha256"] not in draft["release_matches"]:
            issues.append("shared object missing from draft release matches")
        for target, observed in row["builds"].items():
            if observed["issues"]:
                issues.append(
                    f"{target}: missing or conflicting installed build evidence"
                )
            if not observed["store_verified"]:
                report["unverified"].append(f"{target}: {owner} store bytes")
        if any(u["issues"] for u in row["uses"]):
            issues.append("one or more selected uses failed provenance checks")
        if issues:
            row["status"] = "withheld"
            continue
        row["status"] = "matched"
        owners[owner] = dict(source["owners"][owner], redistributable=False)
        # Only the notice reader's projection. LZ4 is a GPKG, not a base VDB row.
        base.append({"cpv": owner, "flags": recipes[owner]["flags"]})
    evidence = {k: source[k] for k in ("release", "sources", "pilot", "tree")}
    evidence.update(review_required=True, packages={}, owners=owners)
    return evidence, base


def write_private(path, value):
    data = (
        json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n"
    ).encode()
    path.write_bytes(data)
    path.chmod(0o600)
    return sha(data)


def bind(args):
    root = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    store = args.store.resolve(strict=True) if args.store else None
    require(store is None or store.is_dir(), "expected a shared store directory")
    out = args.out
    require(not out.exists() and not out.is_symlink(), "destination exists")
    roots = (root, work, store) if store else (root, work)
    require(
        not any(out.resolve().is_relative_to(p) for p in roots), "output inside inputs"
    )
    source, recipes = public(work)
    for path in (args.draft, args.candidates):
        require(
            path.is_file() and not path.is_symlink(), f"expected a regular file: {path}"
        )
    data, csv_data = args.draft.read_bytes(), args.candidates.read_bytes()
    draft, selected = parse(data), selection(csv_data)
    packages, complete = rescan(root, draft, selected)
    report = {
        "review_required": True,
        "draft_sha256": sha(data),
        "candidates_sha256": sha(csv_data),
        "snapshot": draft["snapshot"],
        "snapshot_checked": complete,
        "evidence_sha256": EVIDENCE,
        "base_recipes_sha256": RECIPES,
        "unverified": [
            "Private installation history, source-to-object correspondence and response file contents",
            "Ownership decisions, target and other input notices, attribution completeness and redistribution rights",
        ],
        "targets": {},
        "owners": {
            owner: owner_report(owner, source["inputs"][owner], recipes[owner])
            for owner in BUILD
        },
    }
    if not complete:
        report["unverified"].append("Whole-batch draft snapshot (subset of targets)")
    for cpv in sorted(selected):
        folder = root / cpv.replace("/", "__")
        collect(
            folder, cpv, selected[cpv], packages[cpv], source["inputs"], report, store
        )
    evidence, base = supplement(draft, source, recipes, report)
    with tempfile.TemporaryDirectory(dir=out.parent) as temp:
        directory = Path(temp)
        # Identical owner entries can come from different private selections.
        evidence["binding_sha256"] = {
            "gaps.json": write_private(directory / "gaps.json", report),
            "base-recipes.json": write_private(directory / "base-recipes.json", base),
        }
        write_private(directory / "evidence.json", evidence)
        require(not out.exists() and not out.is_symlink(), "destination exists")
        directory.rename(out)
    return int(
        not evidence["owners"]
        or any(r["status"] == "withheld" for r in report["owners"].values())
    )


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key, help_text in (
        ("work", "unchanged Compress extract.py output"),
        ("draft", "unedited review_owners.py JSON"),
        ("candidates", "selected CSV with header " + ",".join(HEADER)),
        ("captures", "private recaptured directory"),
        ("out", "new private output directory"),
    ):
        parser.add_argument("--" + key, type=Path, required=True, help=help_text)
    parser.add_argument(
        "--store", type=Path, help="shared store instead of per-target stores"
    )
    args = parser.parse_args(argv)
    try:
        return bind(args)
    except (
        OSError,
        ValueError,
        KeyError,
        AttributeError,
        TypeError,
        RuntimeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
