# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind pinned libnuma notices to selected private GNU links. See binding35.md."""

import argparse
import csv
import io
import json
import os
import re
import runpy
import sys
import tempfile
from pathlib import Path

import zstandard

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import review_notices
import review_owners
from check_capture import classify, regular
from review_owners import parse, require, sha
from shared_inputs.Numa.extract import CPV, DEP, LIB, LINKS, REAL

# Byte-for-byte outputs of extract.py at cba60a30cdc143651a683b98d2468cd6e6293238.
REVISION = "74401795299e7be1654b8dd0f72a8b41ab0f639e"
PINS = {
    "mapping.json": "659f6027477cf07636e558622f75a0286bf332202f55a4bda4c7b2e8dc2ec6fe",
    "base-recipes.json": "2505200a498cc8bc636074a0594e0238f83f84a8bf1a3b227c59409fcfb5fb68",
    "evidence.json": "116a238815b4739504717d40ac3ffbb5ccc1715754da7b9dea99b08827d0d750",
}
# Literal additional spelling in the irqbalance debug link. See test_debug_inputs.
GCC_ALIAS = "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnuma.so"
GCC_PART = "gentoo-debug/recovery-20261229/w017/part-02"
GCC_MANIFEST = "d57c1b26ad429de733582c322157655be16a0b77b1d9cbf2c43b5097f75f489e"

# Additional collect.py fields from the dependency GPKG. BINPKGMD5 is
# Portage's identifier. The archive itself is pinned by SHA-256.
BUILD = {
    "BINPKGMD5": "a08e0d2a2491c1748d55558a5609d9c6",
    "BUILD_TIME": "1794152084",
    "CHOST": "x86_64-pc-linux-gnu",
    "EAPI": "8",
    "IUSE": (
        "static-libs abi_x86_32 abi_x86_64 abi_x86_x32 abi_mips_n32 abi_mips_n64 "
        "abi_mips_o32 abi_s390_32 abi_s390_64"
    ),
    "KEYWORDS": "~alpha amd64 arm64 ~loong ~mips ppc ppc64 ~riscv ~s390 ~sparc x86",
    "LDFLAGS": (
        "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs "
        "-g -Werror=odr -Werror=lto-type-mismatch -Werror=strict-aliasing"
    ),
    "SLOT": "0",
    "repository": "gentoo",
}
output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def checked_json(root, name, digest):
    data = regular(root, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {name}")
    return parse(data)


def public(work):
    files = {name: checked_json(work, name, digest) for name, digest in PINS.items()}
    (recipe,) = files["base-recipes.json"]
    owner = files["evidence.json"]["owners"][CPV]
    mapping = files["mapping.json"]
    require(recipe["cpv"] == mapping["owner"] == CPV, "wrong installed CPV")
    texts = {}
    for item in [*owner["upstream"], *owner["texts"].values()]:
        name = item["path"]
        regular(work, name)
        texts[name] = review_notices.checked(work, name, item["sha256"])

    # A public consumer or case ID is never a private selection key.
    paths = {}
    for row in mapping["inputs"]:
        path = row["path"]
        expected = {
            "real": row["real_path"],
            "symlinks": parse(row["symlinks"]),
            "size": row["size"],
            "sha256": row["sha256"],
        }
        require(
            row["owner"] == CPV
            and not row["response_file"]
            and row["sha256"] == LIB
            and row["real_path"] == REAL
            and paths.setdefault(path, expected) == expected,
            "inconsistent public input",
        )
    # Keep the raw key. Never infer aliases by normalizing arbitrary guest paths.
    paths[GCC_ALIAS] = paths[LINKS[0]]
    return recipe, owner, mapping, paths, texts


def selection(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, cases, hashes = {}, set(), set()
    for fields in rows:
        label = f"candidates row {rows.line_num}"
        require(len(fields) == len(HEADER) and all(fields), f"{label}: incomplete row")
        target, case, digest, name, output = fields
        require(
            review_notices.CPV.fullmatch(target)
            and re.fullmatch("[0-9a-f]{24}", case)
            and review_owners.SHA.fullmatch(digest)
            and re.fullmatch(r"[\w+-][\w.+-]*\.json", name, re.ASCII)
            and "\0" not in output,
            f"{label}: invalid identity",
        )
        records = selected.setdefault(target, {})
        require(
            case not in cases and digest not in hashes and name not in records,
            f"{label}: duplicate selection",
        )
        cases.add(case)
        hashes.add(digest)
        records[name] = (case, digest, output)
    require(selected, "empty selection")
    review_owners.unique((t.replace("/", "__"), t) for t in selected)
    return selected


def rescan(root, selected, draft):
    require(
        selected.keys() <= draft["packages"].keys(), "selection outside ownership draft"
    )
    # Check paths before scan() opens any siblings, including excluded probes.
    for target in selected:
        folder = root / target.replace("/", "__")
        regular(folder, "effective.json")
        regular(folder, "records/installed.json")
        links = folder / "records/links-bfd"
        require(
            links.resolve(strict=True) == links and links.is_dir(),
            "unsafe links directory",
        )
        for path in links.glob("*.json"):
            regular(links, path.name)
        if os.path.lexists(folder / "status"):
            require(
                regular(folder, "status").read_bytes().strip() == b"0",
                f"{target}: unsuccessful build",
            )

    fresh, inventory = review_owners.scan(root, selected)
    for target, package in fresh["packages"].items():
        # A private export may omit unselected records. Check every record
        # present against the draft. link() requires each selection below.
        original = draft["packages"][target].copy()
        for group in ("candidates", "excluded"):
            original[group] = {key: original[group].get(key) for key in package[group]}
        require(package == original, f"{target}: stale or edited draft package")
    for cpv, entry in fresh["owners"].items():
        original = draft["owners"][cpv]
        observations = {
            k: original["observations"].get(k) for k in entry["observations"]
        }
        require(
            entry == dict(original, observations=observations),
            f"{cpv}: stale or edited owner observations",
        )

    # The draft snapshot includes inventories for every target, even unused CPVs.
    require(review_owners.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    matches = draft["release_matches"]
    require(
        matches == sorted(set(matches))
        and all(review_owners.SHA.fullmatch(d) for d in matches),
        "invalid release_matches",
    )
    full = selected.keys() == draft["packages"].keys()
    if full:
        body = {key: val for key, val in draft.items() if key != "snapshot"}
        digest = sha(json.dumps([body, inventory], sort_keys=True).encode())
        require(draft["snapshot"] == digest, "stale ownership snapshot")
    return fresh["packages"], full


def link(folder, target, selection, package, name):
    case, digest, output = selection
    raw = checked_json(folder, "records/links-bfd/" + name, digest)
    reason = classify(raw, target)
    require(
        reason is None and raw.get("cp", package["cp"]) == package["cp"],
        f"{target} {name}: {reason or 'wrong package'}",
    )
    require(digest in package["candidates"], f"{target} {name}: not a draft candidate")
    candidate = package["candidates"][digest]
    require(
        candidate["case_id"] == case == raw.get("case_id", case)
        and candidate["output"] == output
        and candidate["record"] == name,
        f"{target} {name}: selected identity mismatch",
    )
    require(
        isinstance(raw["args"], list)
        and raw["args"]
        and type(raw["output_size"]) is int
        and isinstance(raw["inputs"], list)
        and isinstance(raw.get("response_files", []), list)
        and all(
            isinstance(a, str) and a and "\0" not in a
            for a in [raw["argv0"], *raw["args"]]
        ),
        "invalid link command",
    )
    responses = [a[1:] for a in raw["args"] if a.startswith("@") and len(a) > 1]
    require(
        responses == [item["path"] for item in raw.get("response_files", [])],
        "inconsistent response files",
    )
    # The collector expands response files in the guest. Never open guest
    # paths on this machine to infer missing command-line arguments.
    if not responses:
        require(output_path(raw["args"]) == output, "inconsistent output argument")
    require(
        raw.get("input_owners", candidate["input_owners"]) == candidate["input_owners"],
        "conflicting capture owners",
    )
    return raw, candidate


def store_check(store, size):
    path = regular(store, f"{LIB[:2]}/{LIB}.zst")
    require(path.stat().st_size <= 1 << 20, "oversized libnuma store frame")
    blob = path.read_bytes()
    require(
        zstandard.frame_content_size(blob) in (-1, size), "wrong libnuma frame size"
    )
    data = zstandard.ZstdDecompressor(max_window_size=8 << 20).decompress(
        blob, max_output_size=size, allow_extra_data=False
    )
    require(len(data) == size and sha(data) == LIB, "wrong libnuma store bytes")


def inspect_record(target, digest, raw, candidate, paths, report):
    """Inspect every occurrence, even if review_owners collapsed equal paths."""
    for group in ("inputs", "response_files"):
        for index, item in enumerate(raw.get(group, [])):
            path = item["path"]
            require(
                "\0" not in path and type(item["size"]) is int and "error" not in item,
                "invalid input",
            )
            owner = candidate["input_owners"][path]
            proof = candidate["evidence"][path]
            require(
                item.get("owner", owner) == owner, f"{target}: conflicting input owner"
            )
            if not (
                owner == CPV
                or CPV in proof.values()
                or path in paths
                or path == REAL
                or item.get("real") == REAL
                or item["sha256"] == LIB
            ):
                key = owner or "(unresolved)"
                report["uncovered"].setdefault(key, []).append(
                    [target, digest, group, path]
                )
                continue
            issues = []
            if (
                target == CPV
                or owner != CPV
                or CPV not in (proof.get(path), proof.get(REAL))
            ):
                issues.append("expected exact installed owner")
            if group != "inputs" or item.get("response_file", False) is not False:
                issues.append("response file is not a library input")
            if path not in paths:
                issues.append("unmapped path")
            else:
                for field, expected in paths[path].items():
                    if item.get(field) != expected:
                        issues.append(f"{field} mismatch")
            if item.get("real_path", REAL) != REAL:
                issues.append("conflicting real_path")
            report["uses"].append(
                {
                    "target": target,
                    "capture_sha256": digest,
                    "group": group,
                    "index": index,
                    "path": path,
                    "owner": owner,
                    "proof": proof,
                    "real": item.get("real"),
                    "symlinks": item.get("symlinks"),
                    "size": item["size"],
                    "sha256": item["sha256"],
                    "issues": issues,
                }
            )


def installed_build(inst, recipe, owner):
    """Keep missing VDB fields distinct from explicit empty strings."""
    row = next((p for p in inst["packages"] if p["cpv"] == CPV), {})
    expected = dict(
        BUILD,
        **recipe["flags"],
        # The saved GPKG environment exports the same flags for Fortran.
        FFLAGS=recipe["flags"]["CFLAGS"],
        RESTRICT=owner["restrict"],
        ebuild_sha256=recipe["ebuild_sha256"],
        build_environment_sha256=recipe["build_environment_sha256"],
    )
    issues = [] if row else ["missing exact installed CPV"]
    for key, value in expected.items():
        if key not in row:
            if key in ("LICENSE", "USE", "BUILD_ID"):
                issues.append("missing " + key)
        elif row[key] != value:
            issues.append(key + " mismatch")
    return {
        "cpv": row.get("cpv"),
        "fields": {k: row[k] for k in expected if k in row},
        "missing": sorted(expected.keys() - row.keys()),
        "issues": issues,
    }


def collect(root, draft, selected, recipe, owner, paths, store, report):
    packages, full = rescan(root, selected, draft)
    report["snapshot_checked"] = full
    report["targets"], report["uses"], report["uncovered"] = {}, [], {}
    issues = report["issues"] = []
    warnings = report["warnings"] = []
    if not full:
        warnings.append("Subset of draft targets, whole snapshot unchecked")
    missing_restrict = False
    for target, records in sorted(selected.items()):
        folder = root / target.replace("/", "__")
        pkg = packages[target]
        inst = checked_json(folder, "records/installed.json", pkg["installed_sha256"])
        flags = checked_json(folder, "effective.json", pkg["effective_sha256"])
        require(
            flags.get("cpv", target) == target
            and flags.get("target", target) == target
            and isinstance(inst["input_owners"], dict),
            f"{target}: invalid capture metadata",
        )
        info = report["targets"][target] = {
            "installed_sha256": pkg["installed_sha256"],
            "effective_sha256": pkg["effective_sha256"],
            "status_checked": (folder / "status").exists(),
            "records": {},
        }
        if not info["status_checked"]:
            warnings.append(f"{target}: no build status file")
        start = len(report["uses"])
        for name, row in sorted(records.items()):
            case, digest, output = row
            raw, candidate = link(folder, target, row, pkg, name)
            info["records"][digest] = {
                "case_id": case,
                "record": name,
                "output": output,
                "output_sha256": raw["output_sha256"],
            }
            if raw.get("response_files"):
                warnings.append(
                    f"{target} {name}: verify response expansion in the guest"
                )
            if LIB in candidate["inputs"].values():
                require(
                    LIB in draft["release_matches"], "missing libnuma release match"
                )
            inspect_record(target, digest, raw, candidate, paths, report)
        uses = report["uses"][start:]
        if not uses:
            continue
        build = info["installed"] = installed_build(inst, recipe, owner)
        if build["issues"]:
            issues.append(f"{target}: inconsistent or missing installed build")
        missing_restrict |= "RESTRICT" in build["missing"]
        local = store or folder / "store"
        info["store_checked"] = False
        match = next((use for use in uses if not use["issues"]), None)
        if match and (store or os.path.lexists(local)):
            store_check(local, match["size"])
            info["store_checked"] = True
        elif match:
            warnings.append(
                f"{target}: no libnuma store supplied, captured metadata only"
            )

    if CPV in selected:
        issues.append(
            "cannot supply an installed dependency for a selected numactl target"
        )
    if not report["uses"]:
        issues.append("no selected libnuma input")
    if any(u["issues"] for u in report["uses"]):
        issues.append("unverified libnuma input, see uses")
    # One supplemental entry would cover every use. Never mask a conflicting
    # observation by taking a passing example from another link or target.
    if issues:
        return {}
    supplement = dict(owner, redistributable=False)
    if missing_restrict:
        del supplement["restrict"]
        issues.append("missing installed RESTRICT, verify independently")
    return {CPV: supplement}


def bind(work, captures, draft, candidates, out, store=None):
    root = captures.resolve(strict=True)
    work = work.resolve(strict=True)
    if store:
        store = store.resolve(strict=True)
    require(not os.path.lexists(out), "destination exists")
    require(
        not any(out.resolve().is_relative_to(p) for p in (root, work, store) if p),
        "output inside input directory",
    )
    recipe, owner, mapping, paths, texts = public(work)
    raw, csv_data = draft.read_bytes(), candidates.read_bytes()
    original = parse(raw)
    report = {
        "review_required": True,
        "redistributable": False,
        "owner": CPV,
        "public_revision": REVISION,
        "pilot": "gentoo-debug/recovery-20261230/w001/part-01",
        "sources": mapping["sources"],
        "tree": mapping["tree"],
        "patch": mapping["patch"],
        "objects": mapping["objects"],
        "dependency_sha256": DEP,
        "pins": PINS,
        "draft_sha256": sha(raw),
        "candidates_sha256": sha(csv_data),
        "snapshot": original["snapshot"],
        "saved_environment_restrict": owner["restrict"],
        "exceptions": owner["exceptions"],
        "review": [
            "Verify private installation, capture bytes and all owner suggestions.",
            "Check response expansion and build provenance. No roles or rights are attested.",
            "Check missing build fields and RESTRICT. Review unrelated inputs separately.",
            "Review source coverage, attribution, corresponding sources and relinking obligations.",
        ],
    }
    entries = collect(
        root, original, selection(csv_data), recipe, owner, paths, store, report
    )
    if report["issues"]:
        for use in report["uses"]:
            key = use["owner"] or "(unresolved)"
            report["uncovered"].setdefault(key, []).append(
                [use[k] for k in ("target", "capture_sha256", "group", "path")]
            )
    if any(use["path"] == GCC_ALIAS for use in report["uses"]):
        report["gcc_alias"] = {"part": GCC_PART, "manifest_sha256": GCC_MANIFEST}
    files = {
        "evidence.json": {
            "owners": entries,
            "packages": {},
            "review_required": True,
            "snapshot": report["snapshot"],
            "candidates_sha256": report["candidates_sha256"],
        },
        "base-recipes.json": [recipe] if entries else [],
        "gaps.json": report,
    }
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp)
        if entries:
            for name, data in texts.items():
                path = stage / "sources" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                path.chmod(0o600)
        for name, data in files.items():
            with (stage / name).open("x", encoding="utf-8") as stream:
                json.dump(data, stream, sort_keys=True, indent=2, allow_nan=False)
                stream.write("\n")
            (stage / name).chmod(0o600)
        stage.rename(out)
    return int(bool(report["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work", required=True, type=Path, help="pinned extract.py output"
    )
    parser.add_argument(
        "--captures", required=True, type=Path, help="private recaptured root"
    )
    parser.add_argument(
        "--draft", required=True, type=Path, help="unedited review_owners.py draft"
    )
    parser.add_argument(
        "--candidates", required=True, type=Path, help="CSV: " + ",".join(HEADER)
    )
    parser.add_argument(
        "--store", type=Path, help="shared object store instead of per-target store"
    )
    parser.add_argument("--out", required=True, type=Path, help="new private directory")
    args = parser.parse_args()
    try:
        return bind(**vars(args))
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        csv.Error,
        zstandard.ZstdError,
    ) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
