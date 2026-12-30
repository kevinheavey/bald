# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 33 part 03 notices to selected private GNU link records offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import posixpath
import re
import runpy
import sys
import tempfile

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import review_notices as notices
import review_owners as ownership
from check_capture import regular
from pilot.wave33part03 import extract_wave33part03 as extractor
from review_owners import parse, require, sha

output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
# Exact evidence.json from extract_wave33part03.py. Pins the archives, excerpt
# and text digests, review questions and both public revisions.
EXTRACTION_SHA256 = "8e221d30ea927fb3177db17347c66393c869046074783abe349b91c5f9f75e4f"

# configurations.parquet at extractor.SOURCE. All variants for each CPV have
# the same distfiles. The extractor output itself does not carry USE.
COMMON = "abi_x86_64 amd64 elibc_glibc kernel_linux".split()
VARIANTS = {
    "app-admin/hddtemp-0.3_beta15-r29": ("nls",),
    "media-gfx/fbida-2.14_p20241216-r1": ("gif png tiff webp", "gif png test tiff webp"),
    "media-libs/libcanberra-0.30-r8": ("", "pulseaudio"),
    "media-plugins/qmmp-plugin-pack-2.4.0": ("libsamplerate", "libsamplerate test"),
    "media-sound/xwax-1.9": ("alsa fallback",),
    "media-video/untrunc-0_pre20261202": ("",),
    "x11-themes/adwaita-qt-1.4.2-r2": ("", "test"),
}


def selection(data):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    outside = 0
    for row in rows:
        label = f"candidates line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in extractor.TARGETS:
            outside += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid) and ownership.SHA.fullmatch(digest)
            and name == Path(name).name and name.endswith(".json")
            and name.isprintable() and "\\" not in name and "\0" not in output,
            f"{label}: invalid case ID, digest, record basename or output",
        )
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave33part03 candidates")
    return selected, outside


def checked_json(root, name, digest):
    data = regular(root, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {name}")
    return parse(data)


def terms(flags):
    if "RESTRICT" in flags:
        value = flags["RESTRICT"]
        require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                "invalid RESTRICT")
    return ownership.terms(flags)


def metadata(root, cpv, package):
    require(package["cp"] == ownership.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    installed = checked_json(root, "records/installed.json", package["installed_sha256"])
    flags = checked_json(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict), f"{cpv}: invalid installed metadata")
    category, pf = cpv.split("/")
    require(flags.get("cpv", cpv) == flags.get("CPV", cpv) == cpv
            and flags.get("CATEGORY", category) == category and flags.get("PF", pf) == pf,
            f"{cpv}: wrong effective CPV")
    inventory = ownership.unique((p["cpv"], terms(p)) for p in installed["packages"])
    current = terms(flags)
    # A clean compile can leave an older installed target or none at all.
    # Never borrow its RESTRICT for a compile that did not record one.
    if cpv in inventory:
        old = inventory[cpv]
        restrictions = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and len(restrictions) <= 1
                and not old["blocked"], f"{cpv}: conflicting installed target terms")
    inventory[cpv] = current

    target = extractor.TARGETS[cpv]
    require(current["license"] == target["license"], f"{cpv}: effective LICENSE mismatch")
    if "A" in flags:
        expected = sorted(Path(path).name for path in target["files"])
        require(sorted(flags["A"].split()) == expected, f"{cpv}: compile A mismatch")
    if "USE" in flags:
        require(any(sorted(flags["USE"].split()) == sorted(COMMON + extra.split())
                    for extra in VARIANTS[cpv]), f"{cpv}: source USE mismatch")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def absolute(record, path):
    """Compare names inside the capture only. Keep original spellings as evidence keys."""
    return posixpath.normpath(posixpath.join(record["cwd"], path))


def invocation(record, cpv, label):
    args, env = record["args"], record.get("env", {})
    require(isinstance(args, list) and args
            and all(isinstance(s, str) and s and "\0" not in s
                    for s in (record["argv0"], record["cwd"], record["output"], *args))
            and isinstance(env, dict) and all(isinstance(s, str) and "\0" not in s
                                              for s in env.values()),
            f"{label}: invalid arguments or environment")
    reason = check_capture.classify(record, cpv)
    require(reason is None, f"{label}: {reason}")
    require(type(record["output_size"]) is int, f"{label}: invalid output size")
    # An absolute output can hide a probe working directory from classify().
    full = absolute(record, record["output"])
    require(record.get("role") != "configure-probe" and record.get("ebuild_phase") != "configure"
            and full != "/dev/null"
            and not any(d in record["cwd"] + "/" or d in full for d in check_capture.PROBE_DIRS),
            f"{label}: configure probe")
    # The shim records direct @files in order. Never expand them on this host.
    responses = [a[1:] for a in args if a.startswith("@") and len(a) > 1]
    require(responses == [r["path"] for r in record.get("response_files", [])],
            f"{label}: inconsistent response files")
    # Override the shim's a.out default to distinguish a missing -o from an
    # explicit -o a.out when the real output might be inside a response file.
    explicit = output_path(["--output=", *args])
    require(explicit == record["output"] or (responses and not explicit),
            f"{label}: inconsistent output argument")
    return responses


def check_inputs(record, mapping, inventory, label):
    inputs = record["inputs"] + record.get("response_files", [])
    require(len(mapping) == len(inputs), f"{label}: duplicate input path")
    output = absolute(record, record["output"])
    aliases = {}
    for item in inputs:
        path = item["path"]
        owner = mapping[path]
        require(owner and owner in inventory and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        name = absolute(record, path)
        real = item.get("real", name)
        require(type(item["size"]) is int and "\0" not in path and "error" not in item
                and isinstance(real, str) and "\0" not in real and real.startswith("/")
                and posixpath.normpath(real) == real, f"{label}: invalid input {path!r}")
        identity = (item["sha256"], item["size"], owner)
        require(output not in (name, real) and aliases.setdefault(real, identity) == identity,
                f"{label}: overlapping output or conflicting alias for {path!r}")


def links(root, cpv, records, package, installed, inventory):
    directory = root / "records/links-bfd"
    # The notice reviewer also reads siblings to detect duplicate raw hashes.
    require(directory.resolve(strict=True) == directory and directory.is_dir(),
            f"{cpv}: unsafe links directory")
    for path in directory.glob("*.json"):
        regular(directory, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        record = checked_json(directory, name, digest)
        responses = invocation(record, cpv, label)
        case = ownership.candidate(record, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == record.get("case_id", cid) and case["output"] == output
                and record.get("cp", package["cp"]) == package["cp"]
                and record.get("record", name) == name,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == dict(case, record=name)
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")
        mapping = case["input_owners"]
        check_inputs(record, mapping, inventory, label)
        # "approved" selects raw hashes for review_notices. No roles or attestations.
        selected[digest] = dict(record=name, case_id=cid, output=output, input_owners=mapping,
                                inputs=case["inputs"], evidence=case["evidence"],
                                response_files=responses)
    return selected


def observation(draft, cpv, owner, info):
    row = draft["owners"][owner]
    require(notices.CPV.fullmatch(owner) and info["license"]
            and row["license"] == info["license"] and row["observations"][cpv] == info,
            f"{cpv}: inconsistent terms for {owner}")
    require("missing_restrict" not in row and row["notices"] == []
            and all(row[k] is False for k in
                    ("redistributable", "notices_reviewed", "restrictions_reviewed")),
            f"{owner}: expected an unreviewed owner")
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['blocked']}")


def bind(captures, draft, selected):
    packages, inventory, observed = {}, {}, {}
    recipes, warnings = [], []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing draft package")
        package = draft["packages"][cpv]
        installed, effective, inventory[cpv] = metadata(root, cpv, package)
        cases = links(root, cpv, records, package, installed, inventory[cpv])
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        recipes.append(dict(cpv=cpv, effective=effective))
        for key in ("A", "USE"):
            if key not in effective:
                warnings.append(f"{cpv}: no captured {key} to compare with source")
        used = {cpv}
        for digest, case in cases.items():
            if case["response_files"]:
                warnings.append(f"{cpv} {digest}: verify response file expansion")
            for path, owner in case["input_owners"].items():
                used.add(owner)
                if "possible_generators" in case["evidence"][path]:
                    warnings.append(f"{cpv} {digest}: verify generator {owner} for {path!r}")
        for owner in sorted(used):
            require(owner == cpv or owner not in selected, f"{cpv}: cross-target owner {owner}")
            info = inventory[cpv][owner]
            observation(draft, cpv, owner, info)
            observed.setdefault(owner, {})[cpv] = info

    # The draft checksum includes inventories for other parts, which may be absent.
    snapshot = draft["snapshot"]
    require(ownership.SHA.fullmatch(snapshot), "invalid draft snapshot")
    if selected.keys() == draft["packages"].keys():
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventory], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    return packages, recipes, observed, warnings


def owner_inputs(extracted, selected, observed):
    owners, base, unknown = {}, [], {}
    for owner, seen in sorted(observed.items()):
        values = {info["restrict"] for info in seen.values()}
        require(len(values - {None}) <= 1, f"{owner}: conflicting RESTRICT observations")
        # Every observation already matched the same draft LICENSE. One missing
        # restriction stays unknown even when another target observed "".
        flags = {"LICENSE": next(iter(seen.values()))["license"]}
        row = owners[owner] = dict(license=flags["LICENSE"], redistributable=False)
        if None in values:
            unknown[owner] = sorted(c for c, info in seen.items() if info["restrict"] is None)
        else:
            row["restrict"] = flags["RESTRICT"] = values.pop()
        if owner in selected:
            row.update(extracted["owners"][owner])
        else:
            base.append(dict(cpv=owner, flags=flags))
    return owners, base, unknown


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    extracted = checked_json(work, "evidence.json", EXTRACTION_SHA256)
    require((work / "sources").resolve(strict=True) == work / "sources", "unsafe sources directory")
    csv_data, draft_data = args.candidates.read_bytes(), args.draft.read_bytes()
    selected, outside = selection(csv_data)
    draft = parse(draft_data)
    captures = args.captures.resolve(strict=True)
    packages, recipes, observed, warnings = bind(captures, draft, selected)
    owners, base, unknown = owner_inputs(extracted, selected, observed)
    shared = [row["cpv"] for row in base]
    archives = {cpv: extracted["archives"][cpv] for cpv in selected}
    evidence = dict(
        review_required=True, owners=owners, packages=packages, snapshot=draft["snapshot"],
        extractor_sha256={"evidence.json": EXTRACTION_SHA256}, draft_sha256=sha(draft_data),
        candidates_sha256=sha(csv_data), observations=observed, archives=archives,
        source_revision=extracted["source_revision"], public_revision=extracted["public_revision"],
        part=extracted["part"],
    )

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            return path

        result = notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        for issue in result["issues"]:
            owner, _, detail = issue.partition(": ")
            require(owner in shared or (owner in unknown and detail == "unknown RESTRICT"), issue)
        require(result["review_required"] is True and result["owners"].keys() == owners.keys()
                and set(result["uncovered"]) == set(shared) | unknown.keys()
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result.update(
            shared_owners=shared, outside_part_rows=outside, unknown_restrict=unknown,
            unselected_targets=sorted(extractor.TARGETS.keys() - selected.keys()),
            whole_snapshot_checked=selected.keys() == draft["packages"].keys(),
            source_gaps={cpv: archive["gaps"] for cpv, archive in archives.items()},
        )
        result["warnings"].extend(warnings)
        save("gaps.json", result)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for flag, help_text in (
        ("captures", "recaptured directory"),
        ("draft", "original review_owners.py draft"),
        ("candidates", "CSV selection with header " + ",".join(HEADER)),
        ("work", "offline extract_wave33part03.py output"),
        ("out", "new private output directory"),
    ):
        parser.add_argument("--" + flag, type=Path, required=True, help=help_text)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
