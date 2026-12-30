# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 1 notices to an offline selection of private GNU links."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices as notices
import review_owners as owners
from check_capture import PROBE_DIRS, regular
from pilot.wave32part01 import bind_captures as wave32
from review_owners import parse, require, sha

# Exact extract_wave30.py outputs, including all archive, excerpt and text pins.
EXTRACTOR = {
    "owners.json": "1162d2315d127cf25375cd82fa77e8cb1994fb8bf3490cdc3868487755a32e4d",
    "provenance.json": "25ddc51af56254030822c457b3fd8092450e371eb34d890ff5b6ddef4cf47b89",
}
HEADER = wave32.HEADER


def source_uses(cpv):
    """USE alternatives for these archives in the pinned configurations.parquet."""
    common = "abi_x86_64 amd64 elibc_glibc kernel_linux"
    variants = {
        "app-editors/nano-9.3": ["ncurses nls spell unicode"],
        "net-libs/librsync-2.3.4": ["", "test"],
        "net-misc/whois-5.6.6": ["iconv nls"],
    }
    return {tuple(sorted(common.split() + extra.split())) for extra in variants.get(cpv, [""])}


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    outside = 0
    for fields in rows:
        label = f"candidates line {rows.line_num}"
        require(len(fields) == len(HEADER) and all(fields), f"{label}: incomplete row")
        cpv, cid, digest, name, output = fields
        require(notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            outside += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid) and owners.SHA.fullmatch(digest)
            and Path(name).name == name and Path(name).suffix == ".json"
            and name.isprintable() and "\\" not in name and "\0" not in output,
            f"{label}: invalid identity or record basename",
        )
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in digests,
                f"{label}: duplicate selection")
        ids.add(cid)
        digests.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave30part1 candidates")
    return selected, outside


def checked_json(root, name, digest):
    raw = regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {root.name}/{name}")
    return parse(raw)


def terms(row):
    # collect.py omits missing fields. An explicit JSON null is not an observation.
    if "RESTRICT" in row:
        value = row["RESTRICT"]
        require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                "invalid RESTRICT")
    return owners.terms(row)


def metadata(root, cpv, package, archive, warnings):
    require(package["cp"] == owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    inst = checked_json(root, "records/installed.json", package["installed_sha256"])
    flags = checked_json(root, "effective.json", package["effective_sha256"])
    require(inst["target"] == cpv and isinstance(inst["input_owners"], dict)
            and isinstance(inst["packages"], list), f"{cpv}: invalid installed inventory")
    require(flags.get("cpv", cpv) == cpv and flags.get("cp", package["cp"]) == package["cp"],
            f"{cpv}: wrong effective target")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    require(all(isinstance(v, str) and "\0" not in v for v in effective.values()),
            f"{cpv}: invalid effective flags")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")

    expected = [Path(archive["path"]).name]
    if os.path.lexists(root / "archives"):
        lines = regular(root, "archives").read_text(encoding="utf-8").splitlines()
        require(lines and all(line.split() == expected for line in lines),
                f"{cpv}: conflicting compile archives")
    if "A" in flags:
        require(flags["A"].split() == expected, f"{cpv}: effective A differs from source")
    else:
        warnings.append(f"{cpv}: missing effective A")
    if inst.get("target_distfiles") and inst["target_distfiles"] != expected:
        warnings.append(f"{cpv}: installed distfiles differ from the pinned compile source")
    if "USE" not in flags:
        warnings.append(f"{cpv}: missing effective USE")
    elif tuple(sorted(flags["USE"].split())) not in source_uses(cpv):
        # The public source index describes a separate build.
        warnings.append(f"{cpv}: effective USE outside published source configurations")

    inventory = owners.unique((p["cpv"], terms(p)) for p in inst["packages"])
    current = terms(flags)
    # A clean compile need not install the target. A previous installation
    # may contradict the compile but must never fill missing compile fields.
    if cpv in inventory:
        prior = inventory[cpv]
        require(prior["license"] == current["license"] and not prior["blocked"]
                and (None in (prior["restrict"], current["restrict"])
                     or prior["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
        if prior["restrict"] is None:
            warnings.append(f"{cpv}: previous installation has unknown RESTRICT")
    inventory[cpv] = current
    return inst, effective, inventory


def links(root, cpv, records, package, inst, inventory, warnings):
    folder = root / "records/links-bfd"
    # The notice reviewer hashes even unselected siblings to detect duplicates.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in inst.get("target_elf", [])
               if e.get("output_build_id")}
    selected, sizes = {}, {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        rec = checked_json(folder, name, digest)
        wave32.invocation(rec, cpv, label)
        full = os.path.normpath(os.path.join(rec["cwd"], rec["output"]))
        require(rec.get("role") != "configure-probe" and rec.get("ebuild_phase") != "configure"
                and full != "/dev/null"
                and not any(d in full or d in rec["cwd"] + "/" for d in PROBE_DIRS),
                f"{label}: configure probe")
        case = owners.candidate(rec, cpv, inst["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == rec.get("case_id", cid)
                and case["output"] == output and rec.get("cp", package["cp"]) == package["cp"],
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == dict(case, record=name)
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")

        responses = rec.get("response_files", [])
        response_paths = [item["path"] for item in responses]
        if responses:
            # Compare explicit -o even with @files. Never open guest paths.
            args = rec["args"]
            require(response_paths == [a[1:] for a in args if a.startswith("@") and len(a) > 1]
                    and wave32.output_path(["-o", output, *args]) == output,
                    f"{label}: inconsistent response files or output")
            warnings.append(f"{label}: verify response file expansion")
        paths = case["input_owners"]
        inputs = rec["inputs"] + responses
        require(len(paths) == len(inputs) and rec.get("input_owners", paths) == paths,
                f"{label}: duplicate paths or conflicting owners")
        for item in inputs:
            path, size = item["path"], item["size"]
            owner = paths[path]
            require(type(size) is int and sizes.setdefault(item["sha256"], size) == size
                    and "\0" not in path and "\0" not in item.get("real", ""),
                    f"{label}: invalid input {path!r}")
            require(owner and owner in inventory and item.get("owner", owner) == owner,
                    f"{label}: unresolved or conflicting owner for {path!r}")
            if "possible_generators" in case["evidence"][path]:
                warnings.append(f"{label}: verify possible generator {owner} for {path!r}")
        require(any(paths[item["path"]] == cpv for item in rec["inputs"]),
                f"{label}: no target-owned input")
        # review_notices calls this selection "approved". Never supply a role.
        selected[digest] = dict(
            record=name, case_id=cid, output=output, output_sha256=rec["output_sha256"],
            inputs=case["inputs"], response_files=response_paths,
            input_owners=paths, evidence=case["evidence"],
        )
    return selected


def bind(captures, draft, selected, sources, provenance):
    packages, entries, inventories = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        archive = provenance["archives"][cpv]
        inst, flags, inventory = metadata(root, cpv, package, archive, warnings)
        inventories[cpv] = inventory
        require(inventory[cpv]["license"] == sources[cpv]["license"],
                f"{cpv}: effective LICENSE differs from pinned source")
        cases = links(root, cpv, records, package, inst, inventory, warnings)
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        recipes.append(dict(cpv=cpv, effective=flags))
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used):
            require(notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require(owner in draft["owners"], f"{owner}: missing draft owner")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: expected unedited restrictions")
            entry = wave32.owner_terms(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                entries[cpv] = {**sources[cpv], **entry}
            else:
                require(entries.setdefault(owner, entry) == entry,
                        f"{owner}: conflicting installed terms")
                base[owner] = {k.upper(): entry[k] for k in ("license", "restrict") if k in entry}

    # The global checksum includes the installed inventories of unrelated CPVs.
    snapshot = draft["snapshot"]
    require(owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of draft. Global snapshot checksum not recomputed.")
    evidence = dict(
        review_required=True, snapshot=snapshot, snapshot_checked=complete,
        extractor_sha256=EXTRACTOR, packages=packages, owners=entries,
        source_revision=provenance["source"], public_revision=provenance["public"],
        part=provenance["part"], archives={c: provenance["archives"][c] for c in selected},
    )
    return evidence, recipes, [dict(cpv=c, flags=base[c]) for c in sorted(base)], warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    captures = args.captures.resolve(strict=True)
    sources = checked_json(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    provenance = checked_json(work, "provenance.json", EXTRACTOR["provenance.json"])
    csv_bytes = regular(args.candidates.parent.resolve(strict=True), args.candidates.name).read_bytes()
    selected, outside = selection(csv_bytes, sources)
    draft = regular(args.draft.parent.resolve(strict=True), args.draft.name).read_bytes()
    evidence, recipes, base, warnings = bind(captures, parse(draft), selected, sources, provenance)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_bytes))
    shared = [row["cpv"] for row in base]
    unknown = sorted(c for c, row in evidence["owners"].items() if "restrict" not in row)

    # Check paths here. review_notices verifies each selected file's contents.
    for cpv in selected:
        row = sources[cpv]
        for ref in [*row["upstream"], *row["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            data = json.dumps(value, indent=2, sort_keys=True, allow_nan=False)
            path.write_text(data + "\n", encoding="utf-8")
            return path

        result = notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        for issue in result["issues"]:
            cpv = issue.partition(":")[0]
            require(cpv in shared or (cpv in unknown and issue == f"{cpv}: unknown RESTRICT"),
                    issue)
        require(result["review_required"] is True
                and all(o["redistributable"] is False for o in result["owners"].values())
                and set(result["uncovered"]) == set(shared) | set(unknown),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        result.update(
            shared_owners=shared, unknown_restrict=unknown, outside_part_rows=outside,
            unselected_targets=sorted(sources.keys() - selected.keys()),
            snapshot_checked=evidence["snapshot_checked"],
            members_without_excerpts={
                cpv: sorted(archive["members"].keys() - {n["member"] for n in archive["notices"]})
                for cpv, archive in evidence["archives"].items()
            },
        )
        save("gaps.json", result)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "original review_owners.py draft"),
        ("candidates", "CSV with header " + ",".join(HEADER)),
        ("work", "extract_wave30.py output directory"),
        ("out", "new private directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    sys.exit(main())
