#!/usr/bin/env python3
"""Join TerminalBase ncurses evidence to selected GNU link inputs, offline."""

import argparse
import csv
import hashlib
import io
import json
import os
import posixpath
import re
import runpy
import sys
import tarfile
import tempfile
from contextlib import contextmanager
from pathlib import Path

import zstandard

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import owner_paths
import review_notices as notices
import review_owners as owners
import validate
from base_evidence import NC
from review_owners import parse, require, sha, unique

output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]

# terminal_base.py's exact base-evidence.json (also checked in as evidence.json).
EVIDENCE = "19089b17446fd1a2c72f57f6d53167e4e9cb73dfa75c83c6d3ffb3c551cca924"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
# Additional collect.py fields from var/db/pkg/<NC> in the same pinned base.tar.
BUILD = {
    "BUILD_ID": "4",
    "BUILD_TIME": "1796577174",
    "CHOST": "x86_64-pc-linux-gnu",
    "SLOT": "0/6",
    "repository": "gentoo",
    "EAPI": "8",
    "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs",
}


def pinned(work):
    def checked(name, digest):
        check_capture.regular(work, name)
        return notices.checked(work, name, digest)

    evidence = parse(checked("base-evidence.json", EVIDENCE))
    recipes = parse(checked("base-recipes.json", evidence["base_recipes_sha256"]))
    recipe = unique((r["cpv"], r) for r in recipes)[NC]
    info = evidence["owners"][NC]
    for item in [*info["texts"].values(), *info["upstream"]]:
        checked(item["path"], item["sha256"])
    examples = {i["path"]: i for i in evidence["pool_inputs"] if i["owner"] == NC}
    require(
        recipe["location"] == "var/db/pkg/" + NC
        and recipe["flags"]["LICENSE"] == info["license"]
        and all(
            recipe[k] == info[k] for k in ("ebuild_sha256", "build_environment_sha256")
        )
        and evidence["review_required"] is True
        and not evidence["pilot_inputs"],
        "inconsistent TerminalBase evidence",
    )
    return evidence, recipe, examples


@contextmanager
def installed_base(path, digest):
    if path is None:
        yield None
        return
    with path.open("rb") as stream:
        require(
            hashlib.file_digest(stream, "sha256").hexdigest() == digest,
            "wrong base.tar SHA-256",
        )
        stream.seek(0)
        with tarfile.open(fileobj=stream, mode="r:") as archive:
            yield owner_paths.Base(archive)


def selection(data):
    rows = csv.reader(io.StringIO(data.decode(), newline=""), strict=True)
    require(next(rows, None) == HEADER, "wrong candidates.csv header")
    selected, hashes, files = {}, set(), set()
    for row in rows:
        label = f"candidates.csv line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, record, output = row
        require(
            notices.CPV.fullmatch(cpv) and cpv != NC, f"{label}: invalid target CPV"
        )
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", record, re.ASCII),
            f"{label}: invalid case ID, digest or record basename",
        )
        require(
            digest not in hashes and (cpv, record) not in files,
            f"{label}: duplicate selection",
        )
        hashes.add(digest)
        files.add((cpv, record))
        selected.setdefault(cpv, {})[digest] = {
            "case_id": cid,
            "record": record,
            "output": output,
        }
    require(selected, "no selected captures")
    unique((c.replace("/", "__"), c) for c in selected)
    return selected


def read_json(root, name, digest):
    data = check_capture.regular(root, name).read_bytes()
    require(sha(data) == digest, f"{name}: SHA-256 mismatch")
    return parse(data)


def metadata(root, target, package):
    require(
        package["approved"] == {} and package["cp"] == owners.cp(target),
        f"{target}: expected an unedited ownership draft",
    )
    if os.path.lexists(root / "status"):
        require(
            check_capture.regular(root, "status").read_bytes().strip() == b"0",
            f"{target}: unsuccessful build",
        )
    inst = read_json(root, "records/installed.json", package["installed_sha256"])
    effective = read_json(root, "effective.json", package["effective_sha256"])
    require(
        inst["target"] == target
        and effective.get("cpv", target) == target
        and isinstance(inst["input_owners"], dict),
        f"{target}: incorrect snapshot",
    )
    packages = unique((p["cpv"], p) for p in inst["packages"])
    inventory = {cpv: owners.terms(p) for cpv, p in packages.items()}
    inventory[target] = owners.terms(effective)
    return inst, packages.get(NC), inventory


def check_observation(draft, owner, target, terms):
    row = draft["owners"][owner]
    require(
        row["observations"][target] == terms
        and row["license"] == terms["license"]
        and row["notices"] == []
        and "missing_restrict" not in row
        and all(
            row[k] is False
            for k in ("redistributable", "restrictions_reviewed", "notices_reviewed")
        ),
        f"{target}: edited or inconsistent observation for {owner}",
    )


def selected_link(root, target, package, inst, inventory, digest, row):
    name = row["record"]
    rec = read_json(root, "records/links-bfd/" + name, digest)
    reason = check_capture.classify(rec, target)
    args = rec["args"]
    require(
        reason is None
        and type(rec["output_size"]) is int
        and isinstance(args, list)
        and args
        and all(validate.string(s) for s in [rec["argv0"], rec["output"], *args]),
        f"{name}: {reason or 'invalid invocation'}",
    )
    # Match the shim's ordered @file observations. Never open guest paths here.
    responses = [a[1:] for a in args if a.startswith("@") and len(a) > 1]
    require(
        responses == [i["path"] for i in rec.get("response_files", [])],
        f"{name}: response files differ from arguments",
    )
    if not responses:
        require(
            output_path(args) == rec["output"], f"{name}: inconsistent output argument"
        )
    shipped = {
        e["output_build_id"]
        for e in inst.get("target_elf", [])
        if e.get("output_build_id")
    }
    case = owners.candidate(rec, target, inst["input_owners"], inventory, shipped)
    case["record"] = name
    require(
        all(case[k] == v for k, v in row.items())
        and rec.get("case_id", case["case_id"]) == case["case_id"]
        and rec.get("cp", package["cp"]) == package["cp"],
        f"{name}: link identity mismatch",
    )
    require(package["candidates"][digest] == case, f"{name}: stale or edited candidate")
    require(
        rec.get("input_owners", case["input_owners"]) == case["input_owners"],
        f"{name}: conflicting raw ownership",
    )
    return rec, case


def check_build(installed, recipe, info, contents):
    expected = {**recipe["flags"], "RESTRICT": info["restrict"]}
    # collect.py normally has BUILD fields but not the three SHA-256s.
    optional = dict(
        BUILD,
        contents_sha256=contents,
        ebuild_sha256=info["ebuild_sha256"],
        build_environment_sha256=info["build_environment_sha256"],
    )
    expected.update({k: v for k, v in optional.items() if k in installed})
    return {
        "observed": {k: installed.get(k) for k in expected},
        "missing": sorted(expected.keys() - installed.keys()),
        "different": sorted(
            k for k in expected.keys() & installed.keys() if installed[k] != expected[k]
        ),
        "unrecorded": sorted(optional.keys() - installed.keys()),
    }


def path_proof(item, cwd, claims, examples, base, contents):
    if claims != {NC}:
        return "missing or conflicting installed path ownership"
    if base is None:
        # Match the complete captured spelling. In particular, do not collapse
        # '..' before resolving a possible symlink, or borrow a public case ID.
        ref = examples.get(item["path"])
        if ref is None:
            return "path outside TerminalBase examples, verify with --base-tar"
        if item.get("real") != ref["real_path"]:
            return "installed real path mismatch"
        for key in ("symlinks", "size", "sha256"):
            if item.get(key) != ref[key]:
                return f"installed {key} mismatch"
    else:
        proof = base.inspect(item["path"], cwd, item)
        if proof["issues"]:
            return ", ".join(proof["issues"])
        if (
            proof["owner"] != NC
            or proof["claims"][0]["contents_sha256"] != contents
            or item.get("real", posixpath.join(cwd, item["path"])) != proof["real"]
        ):
            return "base owner, CONTENTS or resolved path mismatch"
    return None


def check_store(store, item):
    digest, size = item["sha256"], item["size"]
    path = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    data = validate.decode_member(path.read_bytes(), size)
    require(len(data) == size and sha(data) == digest, "store object mismatch")


def known_path(absolute, names, examples, base):
    """A conflicting claim at a known path must not disappear as an unrelated input."""
    for ref in examples.values():
        if names.intersection(
            {ref["path"], ref["real_path"], *(s["link"] for s in ref["symlinks"])}
        ):
            return True
    if base is not None:
        try:
            real, _ = base.resolve(absolute)
        except ValueError:
            # Build-local directories may be absent from the installed base.
            return False
        return any(c["cpv"] == NC for c in base.claims.get(real, []))
    return False


def audit_link(report, target, digest, rec, case, installed, store, examples, base):
    seen = {}
    for group in ("inputs", "response_files"):
        for index, item in enumerate(rec.get(group, [])):
            path = item["path"]
            owner = case["input_owners"][path]
            require(
                "error" not in item
                and type(item["size"]) is int
                and validate.string(path)
                and item.get("owner", owner) == owner
                and item.get("real_path", item.get("real")) == item.get("real")
                and seen.setdefault(path, item) == item,
                "inconsistent input metadata",
            )
            absolute = posixpath.join(rec["cwd"], path)
            names = {path, absolute, posixpath.normpath(absolute), item.get("real")}
            for link in item.get("symlinks", []):
                # A directory symlink (e.g. /lib64) need not belong to the library.
                name = link["link"]
                if base is not None and name in base.members:
                    dest = base.members.get(base.resolve(name)[0])
                    if dest and dest.isdir():
                        continue
                names.add(name)
            claims = {installed[n] for n in names if n in installed}
            where = [target, digest, group, index, path]
            if owner != NC:
                report["uncovered"].setdefault(owner or "(unresolved)", []).append(
                    where
                )
                if NC in claims or known_path(absolute, names, examples, base):
                    report["issues"].append(
                        [where, "conflicting or unresolved ncurses owner"]
                    )
                continue
            reason = path_proof(
                item, rec["cwd"], claims, examples, base, report["contents_sha256"]
            )
            if reason:
                report["uncovered"].setdefault(NC, []).append(where)
                report["issues"].append([where, reason])
                continue
            if store is not None:
                check_store(store, item)
            report["matches"].append(
                {
                    "input": where,
                    "sha256": item["sha256"],
                    "size": item["size"],
                    "real": item.get("real", absolute),
                    "symlinks": item.get("symlinks", []),
                    "store_checked": store is not None,
                }
            )


def join(args):
    source, recipe, examples = pinned(args.work.resolve(strict=True))
    info = source["owners"][NC]
    (contents,) = {i["contents_sha256"] for i in examples.values()}
    draft_bytes = args.draft.read_bytes()
    draft = parse(draft_bytes)
    snapshot = draft.pop("snapshot")
    require(owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    csv_bytes = args.candidates.read_bytes()
    selected = selection(csv_bytes)
    report = {
        "review_required": True,
        "owner": NC,
        "selected": selected,
        "draft_sha256": sha(draft_bytes),
        "candidates_sha256": sha(csv_bytes),
        "snapshot": snapshot,
        "snapshot_checked": selected.keys() == draft["packages"].keys(),
        "base_evidence_sha256": EVIDENCE,
        "contents_sha256": contents,
        "pins": {
            k: source[k]
            for k in (
                "revision",
                "part",
                "manifest_sha256",
                "pilot",
                "pilot_manifest_sha256",
                "sources",
                "source_index_sha256",
                "base_recipes_sha256",
                "base_tar_sha256",
            )
        },
        "path_source": "base.tar" if args.base_tar else "pool_inputs",
        "targets": {},
        "matches": [],
        "uncovered": {},
        "issues": [],
        "gaps": [
            "The pilot has no ncurses inputs. The release source index has no row for this CPV.",
            "No full patch replay, rebuild, per-file attribution or exception assessment.",
            "Independently review ownership, notice retention and the name-use clause.",
            "The draft does not authenticate build history, release membership or response expansion.",
            "Other owners and targets need separate evidence. No approval or replay.",
        ],
    }
    inventories = {}
    captures = args.captures.resolve(strict=True)
    shared = args.store.resolve(strict=True) if args.store else None
    with installed_base(args.base_tar, source["base_tar_sha256"]) as base:
        for target, rows in sorted(selected.items()):
            package = draft["packages"][target]
            root = captures / target.replace("/", "__")
            inst, installed, inventory = metadata(root, target, package)
            inventories[target] = inventory
            check_observation(draft, target, target, inventory[target])
            meta = {k: package[k] for k in ("installed_sha256", "effective_sha256")}
            meta["status_checked"] = (root / "status").exists()
            report["targets"][target] = meta
            store = shared or root / "store"
            if not os.path.lexists(store):
                store = None
            used = False
            for digest, row in sorted(rows.items()):
                rec, case = selected_link(
                    root, target, package, inst, inventory, digest, row
                )
                used |= NC in case["input_owners"].values()
                audit_link(
                    report,
                    target,
                    digest,
                    rec,
                    case,
                    inst["input_owners"],
                    store,
                    examples,
                    base,
                )
            if used:
                check_observation(draft, NC, target, inventory[NC])
                build = check_build(installed, recipe, info, contents)
                meta["build"] = build
                if (
                    inst.get("base_tar_sha256", source["base_tar_sha256"])
                    != source["base_tar_sha256"]
                ):
                    report["issues"].append(
                        [[target], "conflicting installed base.tar SHA-256"]
                    )
                if build["different"] or build["missing"]:
                    report["issues"].append(
                        [[target], "installed build or terms mismatch"]
                    )

    if report["snapshot_checked"]:
        require(
            sha(json.dumps([draft, inventories], sort_keys=True).encode()) == snapshot,
            "stale ownership snapshot",
        )
    else:
        report["gaps"].append(
            "Partial selection. Global draft checksum not recomputed."
        )
    if not report["matches"]:
        report["issues"].append([[], "no matching selected installed ncurses inputs"])
    ids = [row["case_id"] for rows in selected.values() for row in rows.values()]
    if len(set(ids)) != len(ids):
        report["gaps"].append(
            "Different selected raw captures share a case ID. Review duplicates."
        )
    if any(not row["store_checked"] for row in report["matches"]):
        report["gaps"].append(
            "Missing private store. Only recorded size and SHA-256 compared."
        )
    # One entry would apply to every use of this CPV in the selection.
    supplement = {
        "review_required": True,
        "owners": {} if report["issues"] else {NC: info},
    }
    return supplement, report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name, help_text in (
        ("work", "terminal_base.py output directory"),
        ("draft", "unedited review_owners.py draft"),
        ("candidates", "selected links CSV"),
        ("captures", "private recaptured directory"),
        ("out", "new private output directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    parser.add_argument(
        "--base-tar", type=Path, help="verify additional paths in pinned base.tar"
    )
    parser.add_argument(
        "--store", type=Path, help="shared store instead of per-target stores"
    )
    args = parser.parse_args(argv)
    old = os.umask(0o077)
    try:
        require(
            not args.out.exists() and not args.out.is_symlink(), "destination exists"
        )
        supplement, report = join(args)
        with tempfile.TemporaryDirectory(dir=args.out.parent) as folder:
            for name, value in (("evidence.json", supplement), ("gaps.json", report)):
                (Path(folder) / name).write_text(
                    json.dumps(value, indent=2, sort_keys=True) + "\n"
                )
            Path(folder).rename(args.out)
        return int(bool(report["issues"]))
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        RuntimeError,
        csv.Error,
        tarfile.TarError,
        zstandard.ZstdError,
    ) as error:
        parser.error(str(error))
    finally:
        os.umask(old)


if __name__ == "__main__":
    raise SystemExit(main())
