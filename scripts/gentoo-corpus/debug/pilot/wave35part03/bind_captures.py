# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 03 notices to selected private GNU links offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import posixpath
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices
import review_owners
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from pilot.wave33part01.bind_captures import check_inputs, identity, terms, verified
from pilot.wave35part03 import extract
from review_owners import parse, require, sha

# Exact extract.py outputs. These pin the excerpt and text digests, exceptions,
# full archive inventories, Gentoo files and all six source configurations.
EXTRACTOR = {
    "owners.json": "3dc83ac63781b8ea4286348e67dd069fc9a464ff6432ad443330b87403d34bfb",
    "members.json": "7d348f93328753c102149e9a53c6ac109b9376c4e5dd4e00cbe985780bdbf43f",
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
        require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in extract.TARGETS:
            outside += 1
            continue
        require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
                and name == Path(name).name and Path(name).suffix == ".json"
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid case ID, digest, record basename or output")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave35part03 candidates")
    return selected, outside


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    installed = verified(root, "records/installed.json", package["installed_sha256"])
    flags = verified(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list),
            f"{cpv}: invalid installed metadata")
    identity(installed, cpv)
    identity(flags, cpv)
    inventory = review_owners.unique((row["cpv"], terms(row)) for row in installed["packages"])
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    # A clean compile need not install the package. Keep an older installation
    # from supplying any missing compile fields, especially RESTRICT.
    if cpv in inventory:
        old = inventory[cpv]
        known = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and not old["blocked"] and len(known) <= 1,
                f"{cpv}: conflicting installed and effective terms")
        if old["restrict"] is None:
            warnings.append(f"{cpv}: previous installation has unknown RESTRICT")
    inventory[cpv] = current

    # The extractor verifies one distfile per target. Both libgaminggear
    # configurations use that same file, but only one enables 'test'.
    archive = Path(source["archive"]).name
    uses = [sorted(row["use"].split()) for row in source["configurations"]]
    for key, choices in (("A", [[archive]]), ("USE", uses)):
        if key in flags:
            require(isinstance(flags[key], str) and sorted(flags[key].split()) in choices,
                    f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    if os.path.lexists(root / "archives"):
        lines = regular(root, "archives").read_text(encoding="utf-8").splitlines()
        require(lines and all(line.split() == [archive] for line in lines),
                f"{cpv}: conflicting compile archives")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def check_link(record, cpv, label, warnings):
    identity(record, cpv)
    invocation(record, cpv, label)  # Includes check_capture.classify and the shim's output parser.
    identity(record.get("env", {}), cpv)
    require(re.fullmatch(r"(?:[\w.-]+-)?ld(?:\.bfd)?", posixpath.basename(record["argv0"])),
            f"{label}: expected GNU ld driver")
    # Absolute outputs can hide a probe working directory. Also catch aliases
    # of probe names and /dev/null without resolving guest paths on this host.
    cwd = record["cwd"]
    full = posixpath.normpath(posixpath.join(cwd, record["output"]))
    require(record.get("role") not in ("configure-probe", "probe")
            and record.get("ebuild_phase") != "configure" and record.get("EBUILD_PHASE") != "configure"
            and full.lstrip("/") != "dev/null" and not check_capture.PROBE.fullmatch(posixpath.basename(full))
            and not any(d in cwd + "/" or d in full for d in check_capture.PROBE_DIRS),
            f"{label}: configure probe")
    if cpv == "dev-libs/libgaminggear-0.15.1":
        # FindNOTIFY.cmake uses this source only in TRY_COMPILE. The
        # dependency survives a renamed output or missing EBUILD_PHASE.
        probe = re.compile(r"test_notify_0_7(?:\.c)?\.(?:o|obj)")
        require(not any(probe.fullmatch(posixpath.basename(i["path"])) for i in record["inputs"]),
                f"{label}: libnotify configure probe")
    responses = [i["path"] for i in record.get("response_files", [])]
    if responses:
        args = record["args"]
        require(responses == [a[1:] for a in args if a.startswith("@") and len(a) > 1],
                f"{label}: response order mismatch")
        # -o may only be present inside a response. Check any visible option
        # but never open a captured @path.
        require(output_path(["-o", record["output"], *args]) == record["output"],
                f"{label}: inconsistent output argument")
        warnings.append(f"{label}: verify response expansion and output")
    return responses


def links(root, rows, package, installed, inventory, sizes, warnings):
    cpv = installed["target"]
    folder = root / "records/links-bfd"
    # The notice reader hashes siblings too, to find duplicate selected records.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links directory")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        record = verified(folder, name, digest)
        responses = check_link(record, cpv, label, warnings)
        case = review_owners.candidate(record, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == record.get("case_id", cid) and case["output"] == output
                and record.get("record", name) == name and record.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(original == dict(case, record=name) and original["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited candidate")
        check_inputs(record, case, sizes, label, warnings)
        owners = case["input_owners"]
        require(any(owners[i["path"]] == cpv for i in record["inputs"]),
                f"{label}: no target-owned input")
        # 'approved' selects digests for review_notices. Never assign a role.
        selected[digest] = dict(record=name, case_id=cid, output=output, cwd=case["cwd"],
                                output_sha256=record["output_sha256"], inputs=case["inputs"],
                                response_files=responses, input_owners=owners, evidence=case["evidence"])
    return selected


def bind(captures, draft, selected, sources, members):
    packages, inventories, sizes = {}, {}, {}
    owners, unknown, unselected_code = {}, {}, {}
    recipes, warnings = [], []
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        source = members[cpv]
        installed, effective, inventory = metadata(root, cpv, package, source, warnings)
        inventories[cpv] = inventory
        cases = links(root, rows, package, installed, inventory, sizes, warnings)
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: expected unedited terms")
            item = owner_terms(draft, cpv, owner, inventory[owner])
            if "restrict" not in item:
                unknown.setdefault(owner, []).append(cpv)
            if owner == cpv:
                owners[owner] = {**sources[cpv], **item}
            else:
                shared = owners.setdefault(owner, {})
                for key, value in item.items():
                    require(shared.setdefault(key, value) == value,
                            f"{owner}: conflicting installed {key}")

        packages[cpv] = dict(
            approved=cases, installed_sha256=package["installed_sha256"],
            effective_sha256=package["effective_sha256"],
            observations={owner: inventory[owner] for owner in used},
            archive=dict(path=source["archive"], sha256=source["sha256"], size=source["size"]),
        )
        recipes.append(dict(cpv=cpv, effective=effective))
        unselected_code[cpv] = source["unselected"]

    # Another installation's known value, even "", cannot fill an unknown.
    for owner in unknown:
        owners[owner].pop("restrict", None)
    base = []
    for owner in sorted(owners.keys() - selected.keys()):
        flags = {k.upper(): owners[owner][k] for k in ("license", "restrict") if k in owners[owner]}
        base.append(dict(cpv=owner, flags=flags))

    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    evidence = dict(review_required=True, packages=packages, owners=owners, snapshot=snapshot,
                    extractor_sha256=EXTRACTOR, source_revision=extract.REV,
                    public_revision=extract.PUBLIC, part=extract.PART)
    gaps = dict(shared_owners=[r["cpv"] for r in base], unknown_restrict=unknown,
                unselected_targets=sorted(sources.keys() - selected.keys()),
                unselected_code=unselected_code, snapshot_checked=complete, warnings=warnings)
    return evidence, recipes, base, gaps


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    sources = verified(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = verified(work, "members.json", EXTRACTOR["members.json"])
    csv_data = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(csv_data)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))
    for cpv in selected:
        owner = sources[cpv]
        for item in [*owner["upstream"], *owner["texts"].values()]:
            regular(work / "sources", item["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # review() hashes the selected excerpts and license texts. Its optional
        # public_part pins an older shard unrelated to this extractor.
        report = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = set(gaps["unknown_restrict"])
        for issue in report["issues"]:
            owner, _, detail = issue.partition(": ")
            require(owner in shared or (owner in unknown and detail == "unknown RESTRICT"), issue)
        require(report["review_required"] is True and set(report["uncovered"]) == shared | unknown
                and report["owners"].keys() == evidence["owners"].keys()
                and all(o["redistributable"] is False for o in report["owners"].values()),
                "unexpected notice review result")
        report["warnings"].extend(gaps.pop("warnings"))
        save("gaps.json", dict(report, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(report["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "unedited review_owners.py draft"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "wave35part03 extract.py output directory"),
        ("out", "new private directory for evidence and gaps"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, csv.Error) as error:
        parser.error(str(error))
    if status:
        print("Private draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
