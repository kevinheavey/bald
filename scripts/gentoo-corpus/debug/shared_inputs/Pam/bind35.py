# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Join pinned PAM and libxcrypt notices to selected private links, offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import runpy
import sys
import tempfile

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices as notices
import review_owners as owners
from review_owners import parse, require, sha, unique
from validate import ROOT_LINKS, decode_member

capture_script = Path(__file__).resolve().parents[3] / "ld-capture.py"
output_path = runpy.run_path(str(capture_script))["output_path"]

# Unmodified extract.py outputs. These bind the build recipes, installed
# CONTENTS digests, exact shared inputs, archive pins and every notice ref.
PINS = {
    "base-recipes.json": "34491ca39759b5e79493b46e23f5202ad5285beb7015961297b55d48ee610223",
    "evidence.json": "89a6dc3b7e4aaec6e557e92188fbcebd17f29e99f987c7deaacb516ae0e6da94",
    "ownership.json": "0b0f149ded37d1a4447fbadd480fe18d152666f7d20b9ba27d76c5c5b19f907d",
}
PAM = "sys-libs/pam-1.7.2"
CRYPT = "sys-libs/libxcrypt-4.5.2-r1"
# Additional collect.py fields from var/db/pkg/<cpv>/ in the pinned base.tar.
BUILD = {
    PAM: {"SLOT": "0", "BUILD_ID": "3", "BUILD_TIME": "1794762882"},
    CRYPT: {"SLOT": "0/1", "BUILD_ID": "1", "BUILD_TIME": "1794158187"},
}
GROUPS = {owners.cp(cpv): cpv for cpv in BUILD}
ABIS = "abi_x86_32 abi_x86_64 abi_x86_x32 abi_mips_n32 abi_mips_n64 abi_mips_o32 abi_s390_32 abi_s390_64"
VDB = {
    PAM: {
        "IUSE": f"audit berkdb elogind examples debug nis nls selinux systemd {ABIS} verify-sig",
        "KEYWORDS": "~alpha amd64 arm arm64 ~hppa ~loong ~m68k ~mips ppc ppc64 ~riscv ~s390 ~sparc x86",
    },
    CRYPT: {
        "IUSE": f"+compat static-libs +system test headers-only {ABIS}",
        "KEYWORDS": "~alpha amd64 ~arm arm64 ~hppa ~loong ~m68k ~mips ppc ppc64 ~riscv ~s390 ~sparc x86",
    },
}
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def pinned(work):
    data = {}
    for name, digest in PINS.items():
        check_capture.regular(work, name)
        data[name] = parse(notices.checked(work, name, digest))
    source = data["evidence.json"]["owners"]
    recipes = unique((r["cpv"], r) for r in data["base-recipes.json"])
    for cpv, owner in source.items():
        require(owner["license"] == recipes[cpv]["flags"]["LICENSE"], f"{cpv}: LICENSE")
        for ref in [*owner["upstream"], *owner["texts"].values()]:
            check_capture.regular(work / "sources", ref["path"])
            notices.checked(work / "sources", ref["path"], ref["sha256"])
    return source, recipes, data["ownership.json"]


def selection(data):
    reader = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    for fields in reader:
        label = f"candidates line {reader.line_num}"
        require(len(fields) == len(HEADER), f"{label}: wrong field count")
        cpv, cid, digest, name, output = fields
        require(
            notices.CPV.fullmatch(cpv)
            and re.fullmatch("[0-9a-f]{24}", cid)
            and owners.SHA.fullmatch(digest)
            and name.endswith(".json") and name.isprintable()
            and Path(name).name == name and "\\" not in name
            and output and "\0" not in output,
            f"{label}: invalid selection",
        )
        rows = selected.setdefault(cpv, {})
        require(name not in rows and cid not in ids and digest not in digests,
                f"{label}: duplicate selection")
        ids.add(cid)
        digests.add(digest)
        rows[name] = (cid, digest, output)
    require(selected, "empty selection")
    unique((c.replace("/", "__"), c) for c in selected)
    return selected


def verified(root, name, expected):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == expected, f"SHA-256 mismatch: {name}")
    return parse(raw)


def observation(draft, target, cpv, terms):
    entry = draft["owners"][cpv]
    require(
        entry["observations"][target] == terms
        and entry["notices"] == []
        and all(entry[k] is False for k in (
            "redistributable", "restrictions_reviewed", "notices_reviewed"
        )),
        f"{target}: stale or reviewed owner {cpv}",
    )


def metadata(root, target, draft, base_digest, warnings):
    package = draft["packages"][target]
    require(package["cp"] == owners.cp(target) and package["approved"] == {},
            f"{target}: expected unedited draft")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{target}: failed build")
    else:
        warnings.append(f"{target}: no build status")
    flags = verified(root, "effective.json", package["effective_sha256"])
    inst = verified(root, "records/installed.json", package["installed_sha256"])
    require(inst["target"] == flags.get("cpv", target) == target
            and isinstance(inst["input_owners"], dict), f"{target}: wrong installed target")
    for record in (inst, flags):
        require(record.get("base_tar_sha256", base_digest) == base_digest,
                f"{target}: different base")
    installed = unique((row["cpv"], row) for row in inst["packages"])
    inventory = {cpv: owners.terms(row) for cpv, row in installed.items()}
    # scan() uses the compile environment even if an older target is installed.
    terms = owners.terms(flags)
    inventory[target] = terms
    observation(draft, target, target, terms)
    require(terms["license"] and terms["license"] == draft["owners"][target]["license"]
            and isinstance(flags.get("USE"), str)
            and isinstance(terms["restrict"], str) and not terms["blocked"],
            f"{target}: missing or restricted effective terms")
    for key in ("CFLAGS", "CXXFLAGS"):
        if key not in flags:
            warnings.append(f"{target}: missing effective {key}")
            continue
        values = flags[key].split()
        require([v for v in values if v.startswith("-O")][-1:] == ["-O0"]
                and [v for v in values if re.fullmatch("-g(?:gdb)?[0-3]?", v)][-1:]
                in (["-g"], ["-g2"], ["-g3"]), f"{target}: non-debug {key}")
    return inst, installed, inventory


def invocation(raw, name, target, cp):
    args, env = raw["args"], raw.get("env", {})
    require(isinstance(args, list) and args
            and all(isinstance(s, str) and s and "\0" not in s
                    for s in [raw["argv0"], raw["cwd"], raw["output"], *args])
            and isinstance(env, dict)
            and all(isinstance(s, str) and "\0" not in s for s in env.values()),
            f"{name}: invalid arguments or environment")
    require(check_capture.classify(raw, target) is None
            and type(raw["output_size"]) is int
            and raw.get("cp", cp) == cp
            and raw.get("root_symlinks", ROOT_LINKS) == ROOT_LINKS,
            f"{name}: invalid link or root symlinks")
    responses = [a[1:] for a in args if a.startswith("@") and len(a) > 1]
    require(responses == [i["path"] for i in raw.get("response_files", [])],
            f"{name}: inconsistent response files")
    # Never expand a captured @file in the host namespace.
    if not responses:
        require(output_path(args) == raw["output"], f"{name}: output argument mismatch")


def records(root, target, rows, package, inst, inventory):
    links = root / "records/links-bfd"
    require(links.resolve(strict=True) == links and links.is_dir(), "unsafe links directory")
    # review_notices identifies records by digest across the entire directory.
    # Reject duplicate copies, without parsing or selecting unrelated probes.
    wanted = {digest for _, digest, _ in rows.values()}
    for path in links.glob("*.json"):
        path = check_capture.regular(links, path.name)
        if path.name not in rows:
            require(sha(path.read_bytes()) not in wanted, f"{target}: duplicate record")
    shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
    for name, (cid, digest, output) in sorted(rows.items()):
        raw = verified(links, name, digest)
        invocation(raw, name, target, package["cp"])
        case = owners.candidate(raw, target, inst["input_owners"], inventory, shipped)
        original = package["candidates"][digest]
        require(case["case_id"] == cid == raw.get("case_id", cid)
                and case["output"] == output and name not in package["excluded"]
                and original == dict(case, record=name) and original["owners_reviewed"] is False,
                f"{name}: stale candidate or selection")
        mapping = case["input_owners"]
        require(raw.get("input_owners", mapping) == mapping, f"{name}: conflicting owners")
        inputs = raw["inputs"] + raw.get("response_files", [])
        require(len(mapping) == len(inputs), f"{name}: duplicate input path")
        for group in ("inputs", "response_files"):
            response = group == "response_files"
            for index, item in enumerate(raw.get(group, [])):
                path = item["path"]
                owner = mapping[path]
                require(type(item["size"]) is int and "error" not in item and "\0" not in path
                        and item.get("owner", owner) == owner
                        and item.get("response_file", response) is response
                        and item.get("real_path", item.get("real")) == item.get("real"),
                        f"{name}: invalid input {path!r}")
                yield (dict(target=target, record=name, case_id=cid, capture_sha256=digest,
                            group=group, index=index, path=path, owner=owner,
                            owner_evidence=case["evidence"][path]), item)


def build_evidence(cpv, installed, source, recipe, proof):
    """The binary package ID alone cannot identify a selected file or its terms."""
    expected = {**recipe["flags"], **BUILD[cpv], "RESTRICT": source["restrict"]}
    # Only PAM lacks this VDB file. The pinned environment independently
    # records an empty declaration. Preserve the absence in the report.
    missing = "RESTRICT" not in installed
    if missing and cpv == PAM:
        del expected["RESTRICT"]
    optional = {
        **VDB[cpv],
        "CHOST": "x86_64-pc-linux-gnu", "repository": "gentoo", "EAPI": "8",
        "LDFLAGS": "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs -Wl,--undefined-version",
        "ebuild_sha256": recipe["ebuild_sha256"],
        "installed_ebuild_sha256": recipe["ebuild_sha256"],
        "build_environment_sha256": recipe["build_environment_sha256"],
        "contents_sha256": proof["contents_sha256"],
    }
    expected.update({k: v for k, v in optional.items() if k in installed})
    differences = sorted(k for k, v in expected.items() if installed.get(k) != v)
    recorded = {k: installed.get(k) for k in expected}
    if "FFLAGS" in installed:  # Absent for both pinned builds.
        differences.append("FFLAGS")
        recorded["FFLAGS"] = installed["FFLAGS"]
    return dict(differences=differences, recorded=recorded,
                not_recorded=sorted(optional.keys() - installed.keys()),
                missing_restrict=missing, pinned_restrict=source["restrict"])


def check_blob(store, row):
    digest, size = row["sha256"], row["size"]
    path = check_capture.regular(store, f"{digest[:2]}/{digest}.zst")
    require(path.stat().st_size <= 1 << 20, f"oversized shared object {digest}")
    data = decode_member(path.read_bytes(), size)
    require(len(data) == size and sha(data) == digest, f"wrong object bytes {digest}")


def inspect(use, item, cpv, row, claims, release):
    """Path or digest alone can raise a discrepancy, never establish a match."""
    issues = []
    result = dict(use, sha256=item["sha256"], size=item["size"], real=item.get("real"),
                  symlinks=item.get("symlinks", []), issues=issues, store_checked=False)
    if use["group"] != "inputs":
        issues.append("no pinned response file")
    if use["owner"] != cpv:
        issues.append("missing or conflicting installed owner")
    if row is None or row["owner"] != cpv:
        issues.append("no shared input at this exact path")
        return result
    # Every pinned input has a final real path and a nonempty link chain.
    for key in ("sha256", "size", "symlinks", "real"):
        if item.get(key) != row["real_path" if key == "real" else key]:
            issues.append(f"{key} mismatch")
    if row["sha256"] not in release:
        issues.append("missing draft release match")
    names = [row["path"], row["real_path"]]
    if not any(claims.get(name) == cpv for name in names):
        issues.append("no literal or resolved installed claim")
    names += [s["link"] for s in row["symlinks"] if s["link"] != "/lib64"]
    if any(claims[name] != cpv for name in names if name in claims):
        issues.append("conflicting VDB claim")
    if not issues:
        result["pack"] = {k: row[k] for k in ("pack", "offset", "stored_size")}
    return result


def relevant_owners(use, item, row, by_hash, by_real):
    """Include wrong versions, changed bytes and copies even with a null suggestion."""
    relevant = {
        row["owner"] if row else None,
        by_real.get(item["path"]),
        by_real.get(item.get("real")),
        by_hash.get(item["sha256"]),
    }
    # An unresolved suggestion can carry a conflicting VDB claim for a
    # library absent from the target's package list.
    for claim in [use["owner"], *use["owner_evidence"].values()]:
        if isinstance(claim, str) and notices.CPV.fullmatch(claim):
            relevant.add(GROUPS.get(owners.cp(claim)))
    return sorted(relevant - {None})


def supplements(reports, source, warnings):
    # review_notices applies one owner's evidence to every selected use of
    # that CPV. A single bad use must withhold that owner's entire supplement.
    supplement = {}
    for cpv, report in reports.items():
        uses = report["inputs"]
        builds = report["builds"].values()
        if not uses:
            report["status"] = "no selected input"
        elif any(u["issues"] for u in uses) or any(b["differences"] for b in builds):
            report["status"] = "withheld"
        else:
            report["status"] = "matched"
            supplement[cpv] = dict(source[cpv], redistributable=False)
            if any(not u["store_checked"] for u in uses):
                warnings.append(f"{cpv}: capture store unavailable, input bytes unchecked")
            if any(b["missing_restrict"] for b in builds):
                warnings.append(f"{cpv}: missing VDB RESTRICT, empty only in pinned environment")
    return supplement


def join(args):
    source, recipes, proof = pinned(args.work.resolve(strict=True))
    raw_draft, raw_csv = args.draft.read_bytes(), args.candidates.read_bytes()
    draft, selected = parse(raw_draft), selection(raw_csv)
    snapshot = draft.pop("snapshot")
    release = draft["release_matches"]
    require(owners.SHA.fullmatch(snapshot) and release == sorted(set(release))
            and all(owners.SHA.fullmatch(d) for d in release), "invalid ownership draft")
    release = set(release)
    paths = unique((r["path"], r) for r in proof["inputs"])
    by_hash = {r["sha256"]: r["owner"] for r in paths.values()}
    by_real = {r["real_path"]: r["owner"] for r in paths.values()}
    inventory, targets, warnings, unresolved = {}, {}, [], []
    reports = {
        c: dict(inputs=[], builds={}, review=source[c]["exceptions"],
                contents_sha256=proof["installed"][c]["contents_sha256"],
                ebuild_sha256=recipes[c]["ebuild_sha256"],
                build_environment_sha256=recipes[c]["build_environment_sha256"])
        for c in BUILD
    }
    checked = set()
    captures = args.captures.resolve(strict=True)
    shared_store = args.store.resolve(strict=True) if args.store else None
    for target, rows in sorted(selected.items()):
        root = captures / target.replace("/", "__")
        package = draft["packages"][target]
        inst, installed, inventory[target] = metadata(
            root, target, draft, proof["base_tar_sha256"], warnings
        )
        store = shared_store
        if not store and os.path.lexists(root / "store"):
            store = root / "store"
        other = set()
        targets[target] = dict(installed_sha256=package["installed_sha256"],
                               effective_sha256=package["effective_sha256"],
                               selected=sorted(d for _, d, _ in rows.values()))
        for use, item in records(root, target, rows, package, inst, inventory[target]):
            owner = use["owner"]
            if owner is None:
                unresolved.append(use)
            elif owner != target and owner not in BUILD:
                other.add(owner)
            row = paths.get(item["path"])
            for cpv in relevant_owners(use, item, row, by_hash, by_real):
                report = reports[cpv]
                if owner == cpv:
                    observation(draft, target, cpv, inventory[target][cpv])
                if target not in report["builds"]:
                    build = build_evidence(cpv, installed.get(cpv, {}), source[cpv],
                                           recipes[cpv], proof["installed"][cpv])
                    if cpv in draft["packages"]:
                        build["differences"].append("target cannot be an installed owner")
                    if owner == cpv and draft["owners"][cpv]["license"] != source[cpv]["license"]:
                        build["differences"].append("draft LICENSE")
                    report["builds"][target] = build
                result = inspect(use, item, cpv, row, inst["input_owners"], release)
                if not result["issues"] and store is not None:
                    key = (store, item["sha256"])
                    if key not in checked:
                        check_blob(store, row)
                        checked.add(key)
                    result["store_checked"] = True
                report["inputs"].append(result)
        targets[target]["other_owners"] = sorted(other)

    whole = selected.keys() == draft["packages"].keys()
    if whole:
        require(sha(json.dumps([draft, inventory], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of draft targets. Global snapshot not recomputed.")

    supplement = supplements(reports, source, warnings)
    gaps = dict(
        review_required=True, owners=reports, targets=targets, unresolved=unresolved,
        warnings=warnings, snapshot=snapshot, whole_snapshot_checked=whole,
        pending=[
            "Review every assignment, target and other owner independently.",
            "Verify private build history and any missing VDB fields.",
            "Check linked units, generated files, patches, attribution and source duties.",
        ],
        draft_sha256=sha(raw_draft), candidates_sha256=sha(raw_csv), extractor_sha256=PINS,
        provenance={k: proof[k] for k in ("revision", "pilot", "sources", "base_tar_sha256")},
    )
    return dict(
        evidence=dict(packages={}, owners=supplement, review_required=True),
        base_recipes=[recipes[c] for c in sorted(supplement)], gaps=gaps,
    )


def stage(args):
    require(not os.path.lexists(args.out), "expected new --out directory")
    result = join(args)
    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        def write(name, value):
            data = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
            path = Path(tmp) / name
            path.write_bytes(data)
            path.chmod(0o600)
            return sha(data)

        result["gaps"]["supplement_sha256"] = {
            "evidence.json": write("evidence.json", result["evidence"]),
            "base-recipes.json": write("base-recipes.json", result["base_recipes"]),
        }
        write("gaps.json", result["gaps"])
        require(not os.path.lexists(args.out), "expected new --out directory")
        Path(tmp).rename(args.out)
    reports = result["gaps"]["owners"]
    return int(not result["base_recipes"] or any(r["status"] == "withheld" for r in reports.values()))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for option, help_text in (
        ("work", "unmodified Pam/extract.py output directory"),
        ("draft", "unedited private review_owners.py draft"),
        ("candidates", "selected CSV with header " + ",".join(HEADER)),
        ("captures", "private recaptured directory"),
        ("out", "new directory under private scratch"),
    ):
        parser.add_argument("--" + option, required=True, type=Path, help=help_text)
    parser.add_argument("--store", type=Path, help="shared object store instead of per-target stores")
    args = parser.parse_args(argv)
    try:
        return stage(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError,
            csv.Error, zstandard.ZstdError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
