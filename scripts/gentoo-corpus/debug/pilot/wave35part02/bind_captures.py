# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 02 notices to selected private GNU links, offline."""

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
import review_notices
import review_owners
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, owner_terms
from pilot.wave33part01.bind_captures import check_inputs
from pilot.wave33part02.bind_captures import check_link, checked, identity, notice_owners, terms
from pilot.wave35part02 import extract
from review_owners import parse, require, sha

# Original bytes from this part's extract.prepare(cache, out), including
# all excerpt and license digests, exceptions, USE rows and source inventories.
EXTRACTOR = {
    "owners.json": "74dcee4acc27d0f8cdb0b9fea2e1ddaec7193427f10949950581a4156df37f4e",
    "members.json": "1eaf8e25fca02bf70c2dca031d513deba1bbc23ca1a4179684b8ea4e3c5d90a0",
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
                and Path(name).name == name and Path(name).suffix == ".json"
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid case ID, digest, record basename or output")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        records[name] = cid, digest, output
        ids.add(cid)
        hashes.add(digest)
    require(selected, "no wave35part02 candidates")
    return selected, outside


def compile_flags(root, cpv, flags, audit, warnings):
    archive = Path(audit["archive"]).name
    if os.path.lexists(root / "archives"):
        # capture_archives.py appends one observation per compile hook.
        lines = regular(root, "archives").read_text(encoding="utf-8").splitlines()
        require({tuple(line.split()) for line in lines} == {(archive,)},
                f"{cpv}: compile archives mismatch")
    for key, choices in (("A", [[archive]]), ("USE", [sorted(use.split()) for use in audit["uses"]])):
        if key in flags:
            require(sorted(flags[key].split()) in choices, f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    # Apply review_metadata.capture's debug check when the flags are available.
    for key in ("CFLAGS", "CXXFLAGS"):
        if key in flags:
            tokens = flags[key].split()
            require([t for t in tokens if t.startswith("-O")][-1:] == ["-O0"]
                    and [t for t in tokens if re.fullmatch("-g[0-3]?", t)][-1:]
                    in (["-g"], ["-g2"], ["-g3"]), f"{cpv}: invalid debug {key}")
    if "INHERITED" in flags:
        expected = {Path(p).stem for p in audit["tree"] if p.startswith("gentoo/eclass/")}
        actual = set(flags["INHERITED"].split())
        if actual != expected:
            warnings.append(f"{cpv}: compare inherited eclasses outside extraction {sorted(actual - expected)}"
                            f" and extraction candidates absent from INHERITED {sorted(expected - actual)}")
    return {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}


def metadata(root, cpv, package, source, audit, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    inst = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(inst["target"] == cpv and isinstance(inst["packages"], list)
            and isinstance(inst["input_owners"], dict) and isinstance(inst.get("target_elf", []), list),
            f"{cpv}: invalid installed target or inventory")
    identity(cpv, inst)
    identity(cpv, flags)
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    installed = review_owners.unique((row["cpv"], row) for row in inst["packages"])
    inventory = {owner: terms(row) for owner, row in installed.items()}
    # collect.py can see an older installation or no installation of the target.
    # Only the current compile can supply its effective terms.
    if cpv in installed:
        identity(cpv, installed[cpv])
        old = inventory[cpv]
        known = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and not old["blocked"] and len(known) <= 1,
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    return inst, compile_flags(root, cpv, flags, audit, warnings), inventory


def links(root, cpv, records, package, inst, inventory, warnings, sizes):
    folder = root / "records/links-bfd"
    # review_notices hashes the siblings too, to detect duplicate raw captures.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links-bfd")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        # check_link calls check_capture.classify and checks the shim's visible
        # output argument and ordered @files without opening guest paths.
        responses = check_link(raw, cpv, label, warnings)
        identity(cpv, raw.get("env", {}))
        require(raw.get("role") != "probe" and raw.get("EBUILD_PHASE") != "configure"
                and not raw.get("probe"), f"{label}: configure probe")
        require(re.fullmatch(r"(?:.+-)?ld(?:\.bfd)?", Path(raw["argv0"]).name),
                f"{label}: expected GNU ld")
        case = review_owners.candidate(raw, cpv, inst["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("record", name) == name and raw.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(original == dict(case, record=name) and original["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited candidate")
        check_inputs(raw, case, sizes, label, warnings)
        owners = case["input_owners"]
        require(any(owners[i["path"]] == cpv for i in raw["inputs"]),
                f"{label}: no target-owned input")
        # 'approved' is only the notice reader's lookup by raw digest.
        selected[digest] = dict(record=name, case_id=cid, cwd=raw["cwd"], output=output,
                                output_sha256=raw["output_sha256"], inputs=case["inputs"],
                                response_files=responses, input_owners=owners, evidence=case["evidence"])
    return selected


def bind(captures, draft, selected, sources, members):
    packages, inventories, observations, sizes = {}, {}, {}, {}
    warnings, recipes = [], []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing draft package")
        package = draft["packages"][cpv]
        audit = members[cpv]
        inst, effective, inventory = metadata(root, cpv, package, sources[cpv], audit, warnings)
        inventories[cpv] = inventory
        cases = links(root, cpv, records, package, inst, inventory, warnings, sizes)
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner], f"{owner}: edited restrictions")
            row = owner_terms(draft, cpv, owner, inventory[owner])
            observations.setdefault(owner, {})[cpv] = row
        packages[cpv] = {
            "approved": cases,
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "observations": {owner: inventory[owner] for owner in used},
            "archives": {audit["archive"]: {"size": audit["size"], "sha256": audit["sha256"]}},
        }
        recipes.append(dict(cpv=cpv, effective=effective))

    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True, allow_nan=False).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot needs every installed inventory.")

    # A known value in one installation cannot cover another's missing RESTRICT.
    owners, base, unknown = notice_owners(observations, selected, sources)
    evidence = dict(
        review_required=True, packages=packages, owners=owners, snapshot=snapshot,
        extractor_sha256=EXTRACTOR, source_revision=extract.REV, public_revision=extract.PUBLIC,
        part=extract.PART, part_sum=extract.PART_SUM,
    )
    gaps = dict(
        shared_owners=[r["cpv"] for r in base], unknown_restrict=unknown, snapshot_checked=complete,
        unselected_targets=sorted(sources.keys() - selected.keys()),
        unselected_code={cpv: members[cpv]["unselected"] for cpv in selected},
    )
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    extracted = checked(work, "owners.json", EXTRACTOR["owners.json"])
    members = checked(work, "members.json", EXTRACTOR["members.json"])
    sources = extracted["owners"]
    require(extracted["packages"] == {} and sources.keys() == members.keys() == extract.TARGETS.keys(),
            "unexpected extraction")
    csv_data = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(csv_data)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))
    for cpv in selected:
        source = sources[cpv]
        for ref in [*source["upstream"], *source["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The reviewer hashes every selected excerpt and text. Its optional
        # public-part flag pins an older pilot and must stay unset.
        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        missing = {f"{c}: unknown RESTRICT" for c in gaps["unknown_restrict"]}
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(result["review_required"] is True and result["owners"].keys() == evidence["owners"].keys()
                and result["uncovered"].keys() == shared | gaps["unknown_restrict"].keys()
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        save("gaps.json", dict(result, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "original review_owners.py draft"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "offline wave35part02/extract.py output"),
        ("out", "new private directory for evidence, staged notices and gaps"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    old = os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, csv.Error) as exc:
        parser.error(str(exc))
    finally:
        os.umask(old)
    if status:
        print("Private draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
