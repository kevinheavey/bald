"""Join selected private inputs to recovered Flex notices offline. See binding35.md."""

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

# Complete recover_flex.py output, including all three manifests,
# pack coordinates, exact aliases, trees, patches and notice file digests.
FLEX_SHA256 = "857592a3ff40c5364a6ffd0ee1fd0c7c3657666230cb0b8006d0db4727d25545"
FLEX = "sys-devel/flex-2.6.4-r6"
READLINE = "sys-libs/readline-8.3_p6-r1"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]

# Use the installed builds from the pilot's base.tar. The full-build target
# rows describe different builds of these same CPVs.
# The optional runtime test rederives these pins from the verified archive.
BUILDS = {
    FLEX: {
        "SLOT": "0",
        "BUILD_ID": "3",
        "BUILD_TIME": "1741541586",
        "BINPKGMD5": "8be657569138970d8238a7650cba4966",
        "LDFLAGS": check_capture.LDFLAGS,
        "INHERITED": (
            "toolchain-funcs multilib flag-o-matic libtool out-of-source-utils "
            "multibuild multilib-build multilib-minimal"
        ),
    },
    READLINE: {
        "SLOT": "0/8",
        "BUILD_ID": "1",
        "BUILD_TIME": "1796577283",
        "BINPKGMD5": "15176b9807bbf4b6b6ab888754f0c9a0",
        "LDFLAGS": check_capture.LDFLAGS + " -L.",
        "INHERITED": (
            "toolchain-funcs flag-o-matic multilib out-of-source-utils multibuild "
            "multilib-build multilib-minimal preserve-libs eapi9-pipestatus verify-sig"
        ),
    },
}
INSTALLED = {
    FLEX: {
        "ebuild_sha256": "aad1c17508821a2f34d5feee47497500c6231c6b65b64ac6bd57d1325c6184c2",
        "build_environment_sha256": "101e0888173eab5df869243312b403d09e210cb8144eab2f347c53e315058518",
    },
    READLINE: {
        "ebuild_sha256": "7be693f7673d77b6c1b50b83b5a4323ed9a911bcc2048e9b20cda2770e302118",
        "build_environment_sha256": "6c856c358138f28028bb0aca2df5536ab653d04f80f6a72b2a235a50288e1bf1",
    },
}


def checked_json(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {name}")
    return parse(raw)


def recovered(work):
    report = checked_json(work, "flex.json", FLEX_SHA256)
    for info in report["owners"].values():
        for item in [*info["upstream"], *info["texts"].values()]:
            check_capture.regular(work, item["path"])
            review_notices.checked(work, item["path"], item["sha256"])
    return report


def selection(data):
    rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    for row in rows:
        label = f"candidates row {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(
            review_notices.CPV.fullmatch(cpv)
            and re.fullmatch("[0-9a-f]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and "\0" not in output,
            f"{label}: invalid selection",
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
    """Compare selected snapshots with a fresh, unedited ownership scan."""
    require(selected.keys() <= draft["packages"].keys(), "unknown target in selection")
    for target in selected:
        folder = captures / target.replace("/", "__")
        require(
            check_capture.regular(folder, "status").read_bytes().strip() == b"0",
            f"{target}: failed build",
        )
        check_capture.regular(folder, "effective.json")
        check_capture.regular(folder, "records/installed.json")
        links = folder / "records/links-bfd"
        require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
        for path in links.glob("*.json"):
            check_capture.regular(links, path.name)

    fresh, inventory = review_owners.scan(captures, selected)
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches)) and all(review_owners.SHA.fullmatch(d) for d in matches),
        "invalid release matches",
    )
    require(review_owners.SHA.fullmatch(draft["snapshot"]), "invalid snapshot")
    if selected.keys() == draft["packages"].keys():
        fresh["release_matches"] = matches
        fresh["snapshot"] = sha(json.dumps([fresh, inventory], sort_keys=True).encode())
        require(fresh == draft, "stale or edited ownership draft")
        return True

    # A mixed draft hashes inventories for unselected, possibly absent targets.
    for target, package in fresh["packages"].items():
        require(package == draft["packages"][target], f"{target}: stale draft package")
    for cpv, row in fresh["owners"].items():
        entry = draft["owners"][cpv]
        observed = {t: v for t, v in entry["observations"].items() if t in selected}
        require(dict(entry, observations=observed) == row, f"{cpv}: stale or edited owner")
    return False


def target_metadata(folder, target, package):
    installed = checked_json(folder, "records/installed.json", package["installed_sha256"])
    flags = checked_json(folder, "effective.json", package["effective_sha256"])
    category, pf = target.split("/")
    identity = {"cpv": target, "CPV": target, "target": target, "CATEGORY": category, "PF": pf}
    require(
        installed["target"] == target and all(flags.get(k, v) == v for k, v in identity.items()),
        f"{target}: target mismatch",
    )
    require(
        validate.string(flags["LICENSE"])
        and all(flags[k] == "" or validate.string(flags[k]) for k in ("USE", "RESTRICT"))
        and not review_owners.terms(flags)["blocked"],
        f"{target}: missing terms or blocked RESTRICT",
    )
    # Match review_metadata.capture and pack's effective optimization and debug levels.
    for field in ("CFLAGS", "CXXFLAGS"):
        words = flags[field].split()
        require(
            [w for w in words if w.startswith("-O")][-1:] == ["-O0"]
            and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
            in (["-g"], ["-g2"], ["-g3"]),
            f"{target}: invalid debug {field}",
        )
    require(isinstance(installed["input_owners"], dict), f"{target}: invalid installed owners")
    return installed["input_owners"], unique((p["cpv"], p) for p in installed["packages"])


def selected_record(folder, target, name, identity, package):
    cid, digest, output = identity
    label = f"{target} {name}"
    rec = checked_json(folder / "records/links-bfd", name, digest)
    case = package["candidates"].get(digest)
    require(case is not None, f"{label}: missing or excluded candidate")
    require(
        (case["case_id"], case["record"], case["output"]) == (cid, name, output)
        and rec.get("case_id", cid) == cid
        and rec.get("cp", package["cp"]) == package["cp"]
        and rec.get("configuration", "debug") == "debug"
        and check_capture.classify(rec, target) is None
        and type(rec["output_size"]) is int
        and validate.string(rec["argv0"])
        and isinstance(rec["args"], list),
        f"{label}: invalid candidate identity or link",
    )
    responses = [a[1:] for a in rec["args"] if a.startswith("@") and len(a) > 1]
    require(
        [i["path"] for i in rec.get("response_files", [])] == responses,
        f"{label}: response files differ from arguments",
    )
    return rec, case


def expected_build(owner, recipe):
    return dict(
        BUILDS[owner],
        CHOST="x86_64-pc-linux-gnu",
        EAPI="8",
        repository="gentoo",
        CFLAGS="-O2 -pipe",
        CXXFLAGS="-O2 -pipe",
        LICENSE=recipe["license"],
        USE=recipe["use"],
        RESTRICT=recipe["restrict"],
    )


def input_issues(report, owner, item, group):
    """Match bytes, exact alias, recorded resolution and input group together."""
    obj = report["inputs"].get(item["sha256"])
    if obj is None or obj["owner"] != owner:
        return ["unverified object SHA-256 for this CPV"]
    issues = []
    if type(item["size"]) is not int or item["size"] != obj["size"]:
        issues.append("size mismatch")
    if item.get("real", item["path"]) != obj["installed_path"]:
        issues.append("installed path mismatch")
    aliases = [a for a in obj["aliases"] if a["path"] == item["path"]]
    if not aliases:
        issues.append("unverified path spelling")
    elif not any(
        item.get("symlinks", []) == a["symlinks"]
        and (group == "response_files") is a["response_file"]
        for a in aliases
    ):
        issues.append("symlink chain or input group mismatch")
    return issues


def check_store(store, digest, size):
    obj = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    raw = validate.decode_member(obj.read_bytes(), size)
    require(len(raw) == size and sha(raw) == digest, f"store mismatch: {digest}")


def affected(report, target, owner, item, proof):
    # A wrong assignment must not hide a known object. Treat path, digest and
    # owner as independent leads, then require all three to agree for a match.
    names = {item["path"], item.get("real")}
    found = {
        obj["owner"]
        for digest, obj in report["inputs"].items()
        if item["sha256"] == digest
        or obj["installed_path"] in names
        or any(a["path"] in names for a in obj["aliases"])
    }
    for claim in (owner, item.get("owner"), *proof.values()):
        if isinstance(claim, str) and claim != target and review_notices.CPV.fullmatch(claim):
            found.update(c for c in BUILDS if review_owners.cp(c) == review_owners.cp(claim))
    return found


def build_evidence(owner, installed, recipe):
    expected = expected_build(owner, recipe)
    flags = {k: installed[k] for k in expected if k in installed}
    # Readline has no VDB RESTRICT member. Preserve the absence for review.
    if owner == READLINE and "RESTRICT" not in flags:
        del expected["RESTRICT"]
    issues = [
        f"missing or mismatched installed {k}" for k, v in expected.items() if flags.get(k) != v
    ]
    # collect.py normally omits these. Some older recipes call the compressed
    # environment digest environment_sha256. Check every supplied spelling.
    hashes = {}
    for key in (*INSTALLED[owner], "environment_sha256"):
        if key in installed:
            name = "build_environment_sha256" if key == "environment_sha256" else key
            hashes[name] = installed[key]
            if hashes[name] != INSTALLED[owner][name]:
                issues.append(f"mismatched installed {key}")
    return {"flags": flags, "hashes": hashes, "issues": issues}


def record_inputs(target, rec, case, report):
    for group in ("inputs", "response_files"):
        response = group == "response_files"
        for index, item in enumerate(rec.get(group, [])):
            path = item["path"]
            proposed = case["input_owners"][path]
            require(
                "error" not in item
                and type(item["size"]) is int
                and item.get("response_file", response) is response
                and item.get("real_path", item.get("real")) == item.get("real"),
                f"{target} {case['record']}: inconsistent input metadata",
            )
            proof = case["evidence"][path]
            for owner in affected(report, target, proposed, item, proof):
                issues = input_issues(report, owner, item, group)
                if proposed != owner or item.get("owner", owner) != owner:
                    issues.append("unresolved or conflicting owner")
                yield (
                    owner,
                    {
                        "target": target,
                        "group": group,
                        "index": index,
                        "path": path,
                        "real": item.get("real"),
                        "sha256": item["sha256"],
                        "size": item["size"],
                        "symlinks": item.get("symlinks", []),
                        "proposed_owner": proposed,
                        "issues": issues,
                        "store_checked": False,
                    },
                )


def check_installed(row, owner, paths, matches):
    if row["sha256"] not in matches:
        row["issues"].append("missing release match")
    if paths.get(row["real"] or row["path"]) != owner:
        row["issues"].append("missing or conflicting installed path owner")
    for link in row["symlinks"]:
        # /lib64 routes the lookup. It does not own the library below it.
        name = link["link"]
        if name != "/lib64" and paths.get(name, owner) != owner:
            row["issues"].append("conflicting installed symlink owner")


def reference(owner, recipe):
    suffix = "/" + owner.split("/")[1] + ".ebuild"
    [ebuild] = [f["sha256"] for f in recipe["files"] if f["url"].endswith(suffix)]
    return dict(
        INSTALLED[owner],
        tree_ebuild_sha256=ebuild,
        flags=expected_build(owner, recipe),
    )


def supplement(report, uses, targets):
    owners, gaps = {}, {}
    for owner, observations in uses.items():
        if not observations:
            gaps[owner] = ["No selected shared input for this owner."]
            continue
        issues = {issue for row in observations for issue in row["issues"]}
        if issues:
            gaps[owner] = ["Withheld for the entire selection.", *sorted(issues)]
            continue
        entry = dict(report["owners"][owner], redistributable=False)
        notes = list(entry["exceptions"])
        if any(
            owner in t["installed"]
            and t["installed"][owner]["hashes"].keys() != INSTALLED[owner].keys()
            for t in targets.values()
        ):
            notes.append(
                "Missing private ebuild or build environment hash. The reference hashes "
                "describe the public runtime only."
            )
        if any(
            row["path"].startswith("/usr/lib/gcc/x86_64-pc-linux-gnu/15/") for row in observations
        ):
            notes.append("The public runtime lacks this GCC 15 directory. Verify the capture path.")
        if owner == FLEX:
            notes.append(
                "The installed Flex ebuild differs from the release tree in patches and LTO "
                "handling. Verify the installed recipe and corresponding sources separately."
            )
        if any(row["installed_restrict"] is None for row in observations):
            # The base saved environment declares empty RESTRICT. Do not fill
            # a missing private observation from a reference build.
            del entry["restrict"]
            notes.append("Missing installed RESTRICT. Verify independently before supplying it.")
        if not all(row["store_checked"] for row in observations):
            notes.append("Private store absent. Verify object bytes against the recorded hashes.")
        entry["exceptions"] = notes  # Carry the gaps into review_notices.py warnings.
        owners[owner] = entry
        gaps[owner] = notes
    return owners, gaps


def bind(captures, draft, candidates, work, store=None):
    report = recovered(work.resolve(strict=True))
    captures = captures.resolve(strict=True)
    if store is not None:
        store = store.resolve(strict=True)
        require(store.is_dir(), "expected a shared store directory")
    raw, csv_data = draft.read_bytes(), candidates.read_bytes()
    draft = parse(raw)
    selected = selection(csv_data)
    snapshot_checked = check_draft(captures, selected, draft)
    uses = {owner: [] for owner in BUILDS}
    targets, verified = {}, set()
    matches = set(draft["release_matches"])
    for target in sorted(selected):
        folder = captures / target.replace("/", "__")
        package = draft["packages"][target]
        paths, packages = target_metadata(folder, target, package)
        objects = store or folder / "store"
        if store is None and not objects.exists() and not objects.is_symlink():
            objects = None
        records, installed = {}, {}
        for name, identity in sorted(selected[target].items()):
            cid, digest, output = identity
            rec, case = selected_record(folder, target, name, identity, package)
            records[digest] = {"record": name, "case_id": cid, "output": output}
            for owner, row in record_inputs(target, rec, case, report):
                if owner not in installed:
                    installed[owner] = build_evidence(
                        owner, packages.get(owner, {}), report["provenance"][owner]
                    )
                row["capture_sha256"] = digest
                row["installed_restrict"] = installed[owner]["flags"].get("RESTRICT")
                row["issues"].extend(installed[owner]["issues"])
                if owner in draft["packages"]:
                    row["issues"].append("owner is also a draft target")
                check_installed(row, owner, paths, matches)
                if not row["issues"] and objects is not None:
                    key = (objects, row["sha256"])
                    if key not in verified:
                        check_store(objects, row["sha256"], row["size"])
                        verified.add(key)
                    row["store_checked"] = True
                uses[owner].append(row)
        targets[target] = {
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "records": records,
            "installed": installed,
        }
    owners, gaps = supplement(report, uses, targets)
    return {
        "review_required": True,
        "owners": owners,
        "gaps": gaps,
        "uses": uses,
        "targets": targets,
        "draft_sha256": sha(raw),
        "candidates_sha256": sha(csv_data),
        "snapshot_checked": snapshot_checked,
        "flex_sha256": FLEX_SHA256,
        "base_tar_sha256": validate.PINS["base_tar_sha256"],
        "reference": {o: reference(o, report["provenance"][o]) for o in BUILDS if uses[o]},
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for option in ("captures", "draft", "candidates", "work", "out"):
        parser.add_argument("--" + option, required=True, type=Path)
    parser.add_argument(
        "--store", type=Path, help="shared private store instead of per-target stores"
    )
    args = parser.parse_args(argv)
    try:
        result = bind(args.captures, args.draft, args.candidates, args.work, args.store)
        with open(
            args.out,
            "x",
            encoding="utf-8",
            opener=lambda path, flags: os.open(path, flags, 0o600),
        ) as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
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
    if not result["owners"]:
        return 1
    for rows in result["uses"].values():
        if any(
            row["issues"] or not row["store_checked"] or row["installed_restrict"] is None
            for row in rows
        ):
            return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
