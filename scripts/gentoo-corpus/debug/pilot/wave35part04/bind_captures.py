# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 35 part 04 notices to selected local GNU captures for private review."""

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
import review_notices
import review_owners
from check_capture import regular
from pilot.wave32part01.bind_captures import HEADER, owner_terms
from pilot.wave33part02.bind_captures import check_link, checked, identity, notice_owners, terms
from pilot.wave35part04 import extract
from review_owners import parse, require, sha

# Exact output of this directory's extract.prepare. These also pin the paths
# and digests of every notice, the exception notes and all six configurations.
EXTRACTOR = {
    "owners.json": "a9c3413a5b9ba27454e15664a04392aafdc32bc51e68db9f006091196795581b",
    "members.json": "136c1cc2581be55fbd451e63d72b7d5904db19c966aa004b87cf8de80f7a3d98",
}


def selection(data):
    reader = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(reader, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    outside = 0
    for row in reader:
        label = f"candidates line {reader.line_num}"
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
        require(cid not in ids and digest not in hashes and name not in records,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave35part04 candidates")
    return selected, outside


def sidecars(root, cpv, archive, warnings):
    hashes = {}
    if os.path.lexists(root / "status"):
        raw = regular(root, "status").read_bytes()
        require(raw.strip() == b"0", f"{cpv}: failed build")
        hashes["status"] = sha(raw)
    else:
        warnings.append(f"{cpv}: no build status")
    if os.path.lexists(root / "archives"):
        # capture_archives.py appends a line each time bashrc is sourced.
        raw = regular(root, "archives").read_bytes()
        observations = {tuple(line.split()) for line in raw.decode().splitlines()}
        require(observations == {(Path(archive).name,)}, f"{cpv}: compile archives mismatch")
        hashes["archives"] = sha(raw)
    return hashes


def metadata(root, cpv, package, source, members, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    inst = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(inst["target"] == cpv and isinstance(inst["packages"], list)
            and isinstance(inst["input_owners"], dict) and isinstance(inst.get("target_elf", []), list),
            f"{cpv}: invalid installed metadata")
    identity(cpv, inst)
    identity(cpv, flags)
    distfiles = inst.get("target_distfiles", [])
    require(distfiles in ([], [Path(members["archive"]).name]), f"{cpv}: installed distfiles mismatch")
    for key in ("A", "USE", "INHERITED", "CFLAGS", "CXXFLAGS"):
        if key in flags:
            require(isinstance(flags[key], str) and "\0" not in flags[key], f"{cpv}: invalid {key}")
    # Match review_metadata.capture when compiler flags were recorded.
    for key in ("CFLAGS", "CXXFLAGS"):
        if key in flags:
            words = flags[key].split()
            require([w for w in words if w.startswith("-O")][-1:] == ["-O0"]
                    and [w for w in words if re.fullmatch("-g[0-3]?", w)][-1:]
                    in (["-g"], ["-g2"], ["-g3"]), f"{cpv}: invalid debug {key}")
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in inst["packages"])
    evidence = dict(installed_sha256=package["installed_sha256"],
                    effective_sha256=package["effective_sha256"],
                    sidecar_sha256=sidecars(root, cpv, members["archive"], warnings))
    # A clean compile may have a previous installation or none at all. It
    # cannot supply any fields missing in the target's compile environment.
    if cpv in inventory:
        old = inventory[cpv]
        evidence["installed_target"] = old
        known = {old["restrict"], current["restrict"]} - {None}
        require(old["license"] == current["license"] and not old["blocked"] and len(known) <= 1,
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    # members["use"] only describes the first PNMixer configuration.
    choices = members["configurations"]
    for key in ("A", "USE"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
            continue
        actual = sorted(flags[key].split())
        if key == "A":
            choices = [c for c in choices if sorted(Path(p).name for p in c["files"]) == actual]
        else:
            choices = [c for c in choices if sorted(c["use"].split()) == actual]
        require(choices, f"{cpv}: source {key} mismatch")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "USE", "A", "INHERITED") if k in flags}
    evidence["source"] = dict(archive=members["archive"], sha256=members["sha256"],
                              size=members["size"], configurations=choices, patches=members["patches"])
    return inst, effective, inventory, evidence


def inputs(raw, case, cpv, label, sizes, warnings):
    owners = case["input_owners"]
    items = raw["inputs"] + raw.get("response_files", [])
    require(len(owners) == len(items) and raw.get("input_owners", owners) == owners,
            f"{label}: duplicate path or conflicting owner map")

    # Only compare paths in the guest namespace. Never open a linker argument.
    def absolute(path):
        return posixpath.normpath(posixpath.join(raw["cwd"], path))

    aliases = {}
    output = absolute(raw["output"])
    for item in items:
        path, size, digest = item["path"], item["size"], item["sha256"]
        owner = owners[path]
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        name = absolute(path)
        real = item.get("real", name)
        require("error" not in item and type(size) is int and sizes.setdefault(digest, size) == size
                and "\0" not in path and isinstance(real, str) and "\0" not in real
                and real.startswith("/") and posixpath.normpath(real) == real,
                f"{label}: invalid input {path!r}")
        require(output not in (name, real) and aliases.setdefault(real, (digest, owner)) == (digest, owner),
                f"{label}: output overlap or inconsistent alias for {path!r}")
        if "possible_generators" in case["evidence"][path]:
            warnings.append(f"{label}: verify generator {owner} for {path!r}")
    require(any(owners[i["path"]] == cpv for i in raw["inputs"]), f"{label}: no target-owned input")


def links(root, cpv, rows, package, installed, inventory, sizes, warnings):
    folder = root / "records/links-bfd"
    # review_notices hashes siblings too, to detect duplicate raw records.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links directory")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        # Includes check_capture.classify, normalized probe paths, response
        # order and the shim's output parser, without expanding guest @files.
        responses = check_link(raw, cpv, label, warnings)
        identity(cpv, raw.get("env", {}))
        require(raw.get("role") != "probe" and raw.get("EBUILD_PHASE") != "configure",
                f"{label}: configure probe")
        require(re.fullmatch(r"(?:[\w.+-]+-)?ld(?:\.bfd)?", posixpath.basename(raw["argv0"]))
                and raw.get("configuration", "debug") == "debug"
                and raw.get("attempt", "bfd") == "bfd" and "output_error" not in raw,
                f"{label}: inconsistent GNU link")
        case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("record", name) == name and raw.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == dict(case, record=name)
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")
        inputs(raw, case, cpv, label, sizes, warnings)
        # "approved" is review_notices' raw digest selector. Omit role decisions.
        selected[digest] = dict(
            case_id=cid, record=name, output=output, output_sha256=raw["output_sha256"],
            cwd=case["cwd"], inputs=case["inputs"], response_files=responses,
            input_owners=case["input_owners"], evidence=case["evidence"],
        )
    return selected


def source_gaps(cpv, row, flags):
    target = extract.TARGETS[cpv]
    inherited = set(flags.get("INHERITED", "").split())
    return {
        "missing_fields": [k for k in ("A", "USE", "INHERITED") if k not in flags],
        "unselected_code": row["unselected"],
        "other_member_count": len(row["other_members"]),
        "patches_without_excerpts": [p for p, span in target["patches"].items() if span is None],
        "additional_eclasses": sorted(inherited - set(target["eclasses"].split())),
    }


def bind(captures, draft, selected, sources, members):
    packages, inventories, observed, sizes = {}, {}, {}, {}
    recipes, warnings, gaps = [], [], {}
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        row = members[cpv]
        inst, flags, inventory, bound = metadata(root, cpv, package, sources[cpv], row, warnings)
        inventories[cpv] = inventory
        cases = links(root, cpv, rows, package, inst, inventory, sizes, warnings)
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner], f"{owner}: edited restrictions")
            observed.setdefault(owner, {})[cpv] = owner_terms(draft, cpv, owner, inventory[owner])
        bound["approved"] = cases
        bound["observations"] = {owner: inventory[owner] for owner in used}
        packages[cpv] = bound
        gaps[cpv] = source_gaps(cpv, row, flags)

        # review_owners overlays the compile terms on the installed target.
        # A path outside its build root needs its own installation evidence.
        previous = [[digest, path] for digest, case in cases.items()
                    for path, owner in case["input_owners"].items()
                    if owner == cpv and "build_root" not in case["evidence"][path]]
        if previous:
            require("installed_target" in bound, f"{cpv}: missing installed target for external input")
            gaps[cpv]["installed_inputs"] = previous
            warnings.append(f"{cpv}: verify inputs from a previous installation separately")
            if bound["installed_target"]["restrict"] is None:
                # Project the conservative value to both notice-review inputs.
                # The original compile observation is preserved in evidence.
                observed[cpv][cpv].pop("restrict", None)
                flags.pop("RESTRICT", None)
        recipes.append(dict(cpv=cpv, effective=flags))

    # The draft checksum includes every installed package for every target.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventories], sort_keys=True, allow_nan=False).encode())
                == snapshot, "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    # Keep RESTRICT absent if even one contributing installation lacks it.
    owners, base, unknown = notice_owners(observed, selected, sources)
    evidence = dict(
        review_required=True, snapshot=snapshot, packages=packages, owners=owners,
        extractor_sha256=EXTRACTOR, source_revision=extract.REV,
        public_revision=extract.PUBLIC, part=extract.PART,
    )
    report = dict(
        shared_owners=[r["cpv"] for r in base], unknown_restrict=unknown,
        snapshot_checked=complete, unselected_targets=sorted(sources.keys() - selected.keys()),
        source_gaps=gaps,
    )
    return evidence, recipes, base, report, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    sources = checked(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    members = checked(work, "members.json", EXTRACTOR["members.json"])
    csv_data = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(csv_data)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, sources, members)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))
    for cpv in selected:
        owner = sources[cpv]
        for ref in [*owner["upstream"], *owner["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The reviewer checks each selected upstream passage and license text
        # against its pinned digest. Its public_part option pins an older pilot.
        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = {f"{cpv}: unknown RESTRICT" for cpv in gaps["unknown_restrict"]}
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in unknown, issue)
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
        ("captures", "recaptured directory"),
        ("draft", "original review_owners.py draft JSON"),
        ("candidates", "UTF-8 selection with header " + ",".join(HEADER)),
        ("work", "wave35part04 extract.py output directory"),
        ("out", "new private directory for evidence, notice drafts and gaps"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, csv.Error) as error:
        parser.error(str(error))
    if status:
        print("Private draft has open notice or restriction issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
