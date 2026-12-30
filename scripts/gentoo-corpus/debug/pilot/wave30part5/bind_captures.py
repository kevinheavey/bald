# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 5 notice excerpts to selected private GNU links offline."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import review_notices
import review_owners
from check_capture import PROBE_DIRS, regular
from pilot.wave30part5 import extract_wave30part5 as extract
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from review_owners import parse, require, sha, unique

# extract_wave30part5.prepare() and its recipe at 8086c88afc34. The owners
# index pins the exact paths, excerpt hashes, license texts and review notes.
OWNERS = "4584667bd815b249396431df0b42b841745ecf1165c1bc8b5c6000d6143a2b9d"
TARGETS = "b35d972ace72fc0d60e4e649a1e8078d3f40c56a5ff5cd8cf74a9ead0a553d7b"


def source_uses(cpv):
    """All 13 configurations.parquet rows for these 11 single-archive targets."""
    flags = "abi_x86_64 amd64 elibc_glibc kernel_linux"
    if cpv == "sys-apps/sandbox-2.49":
        flags = "abi_x86_32 " + flags + " nnp"
    if cpv in ("sys-apps/sandbox-2.49", "dev-lang/gprolog-1.5.0-r1"):
        return (flags, flags + " test")
    return (flags,)


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    outside = 0
    for row in rows:
        label = f"candidates line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            outside += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
            and Path(name).name == name and name.endswith(".json") and name.isprintable()
            and "\\" not in name and "\0" not in output,
            f"{label}: invalid identity or record basename",
        )
        cases = selected.setdefault(cpv, {})
        require(cid not in ids and digest not in digests and name not in cases,
                f"{label}: duplicate selection")
        ids.add(cid)
        digests.add(digest)
        cases[name] = (cid, digest, output)
    require(selected, "no wave30part5 candidates")
    return selected, outside


def checked(root, name, digest):
    data = regular(root, name).read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch: {name}")
    return parse(data)


def terms(row):
    # collect.py omits unreadable fields. Only a recorded "" proves emptiness.
    if "RESTRICT" in row:
        value = row["RESTRICT"]
        require(isinstance(value, str) and (not value or value.strip()) and "\0" not in value,
                "invalid RESTRICT")
    return review_owners.terms(row)


def metadata(root, target, package, warnings):
    cpv = target["cpv"]
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected an unedited ownership draft")
    if os.path.lexists(root / "status"):
        require(regular(root, "status").read_bytes().strip() == b"0", f"{cpv}: failed build")
    installed = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    category, pf = cpv.split("/")
    require(flags.get("cpv", cpv) == flags.get("CPV", cpv) == cpv
            and flags.get("CATEGORY", category) == category and flags.get("PF", pf) == pf,
            f"{cpv}: effective target mismatch")
    require(isinstance(installed["input_owners"], dict) and isinstance(installed["packages"], list)
            and isinstance(installed.get("target_elf", []), list), f"{cpv}: invalid inventory")
    inventory = unique((p["cpv"], terms(p)) for p in installed["packages"])
    current = terms(flags)
    require(current["license"] == target["license"], f"{cpv}: effective LICENSE mismatch")
    # A clean compile need not install the target. Check any older VDB entry
    # before applying review_owners.scan's effective metadata override.
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed target terms")
        if old["restrict"] is None:
            warnings.append(f"{cpv}: previous installation has unknown RESTRICT")
    inventory[cpv] = current

    archive = Path(target["file"]).name
    if os.path.lexists(root / "archives"):
        lines = regular(root, "archives").read_text(encoding="utf-8").splitlines()
        require(lines and all(line.split() == [archive] for line in lines),
                f"{cpv}: conflicting compile archives")
    for key, choices in (("A", (archive,)), ("USE", source_uses(cpv))):
        if key in flags:
            require(" ".join(sorted(flags[key].split())) in choices, f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("A", "USE", "LICENSE", "RESTRICT") if k in flags}
    return installed, effective, inventory


def check_inputs(raw, case, cpv, label, warnings):
    paths = case["input_owners"]
    inputs = raw["inputs"] + raw.get("response_files", [])
    require(len(paths) == len(inputs), f"{label}: duplicate input path")
    require(raw.get("input_owners", paths) == paths, f"{label}: conflicting owner map")
    sizes = {}
    for item in inputs:
        path = item["path"]
        owner = paths[path]
        require(type(item["size"]) is int and sizes.setdefault(item["sha256"], item["size"]) == item["size"]
                and "\0" not in path and "\0" not in item.get("real", ""),
                f"{label}: invalid input {path!r}")
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        if "possible_generators" in case["evidence"][path]:
            warnings.append(f"{label}: verify generator {owner} for {path!r}")
    require(any(paths[i["path"]] == cpv for i in raw["inputs"]), f"{label}: no target-owned input")


def links(root, cpv, selected, package, installed, inventory, warnings):
    folder = root / "records/links-bfd"
    # The notice reviewer hashes *all* sibling records looking for repeats.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), "unsafe links-bfd")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    cases = {}
    for name, (cid, digest, output) in sorted(selected.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        invocation(raw, cpv, label)
        # An absolute output can hide the probe directory from link_role.
        require(raw.get("role") != "configure-probe" and raw.get("ebuild_phase") != "configure"
                and not any(d in raw["cwd"] + "/" for d in PROBE_DIRS), f"{label}: configure probe")
        responses = raw.get("response_files", [])
        if responses:
            # Check direct arguments only. Never expand paths on the host.
            args = raw["args"]
            require([i["path"] for i in responses] ==
                    [a[1:] for a in args if a.startswith("@") and len(a) > 1],
                    f"{label}: response file order mismatch")
            if any(a.startswith(("-o", "--output=")) or a == "--output" for a in args):
                require(output_path(args) == output, f"{label}: inconsistent output argument")
            warnings.append(f"{label}: verify response file expansion")
        case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("cp", package["cp"]) == package["cp"], f"{label}: identity mismatch")
        proposal = package["candidates"].get(digest)
        require(proposal == dict(case, record=name) and proposal["owners_reviewed"] is False,
                f"{label}: stale or edited ownership candidate")
        check_inputs(raw, case, cpv, label, warnings)
        # Preserve exact path spellings, including response files. Omit roles.
        fields = ("case_id", "output", "inputs", "input_owners", "evidence")
        cases[digest] = dict(record=name, **{k: case[k] for k in fields})
    return cases


def bind(captures, draft, selected, sources):
    targets = unique((row["cpv"], row) for row in extract.TARGETS)
    owners, packages, inventories = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        target = targets[cpv]
        installed, effective, inventory = metadata(root, target, package, warnings)
        inventories[cpv] = inventory
        cases = links(root, cpv, records, package, installed, inventory, warnings)
        recipes.append(dict(cpv=cpv, effective=effective))
        # "approved" is the notice reader's lookup by raw capture digest.
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"],
                             archive={k: target[k] for k in ("file", "size", "sha256")})
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used | {cpv}):
            require("missing_restrict" not in draft["owners"][owner], "expected unedited terms")
            info = owner_terms(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                require(info["license"] == sources[cpv]["license"], f"{cpv}: source LICENSE mismatch")
                owners[owner] = {**sources[cpv], **info}
            else:
                require(owner not in draft["packages"], f"{cpv}: cross-target owner {owner}")
                require(owners.setdefault(owner, info) == info, f"{owner}: conflicting installed terms")
                base[owner] = {k.upper(): info[k] for k in ("license", "restrict") if k in info}

    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = inventories.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    evidence = dict(review_required=True, packages=packages, owners=owners,
                    snapshot=snapshot, snapshot_checked=complete,
                    extractor_sha256={"owners.json": OWNERS}, targets_sha256=TARGETS,
                    sources=extract.SOURCE, public_part=extract.PART, manifest_sha256=extract.MANIFEST)
    return evidence, recipes, [dict(cpv=c, flags=base[c]) for c in sorted(base)], warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    captures = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    require(sha(regular(HERE, "targets.json").read_bytes()) == TARGETS, "changed targets.json")
    sources = checked(work, "owners.json", OWNERS)["owners"]
    csv_bytes = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    draft_bytes = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    selected, outside = selection(csv_bytes, sources)
    evidence, recipes, base, warnings = bind(captures, parse(draft_bytes), selected, sources)
    evidence.update(draft_sha256=sha(draft_bytes), candidates_sha256=sha(csv_bytes))
    for cpv in selected:
        info = sources[cpv]
        for item in [*info["upstream"], *info["texts"].values()]:
            regular(work, item["path"])  # review_notices checks the bytes below

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            return path

        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work, public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = [row["cpv"] for row in base]
        unknown = sorted(c for c, info in evidence["owners"].items() if "restrict" not in info)
        for issue in result["issues"]:
            owner, _, detail = issue.partition(": ")
            require(owner in shared or (owner in unknown and detail == "unknown RESTRICT"), issue)
        require(result["review_required"] is True and set(result["uncovered"]) == set(shared + unknown)
                and all(row["redistributable"] is False for row in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        result.update(shared_owners=shared, unknown_restrict=unknown, outside_part_rows=outside,
                      unselected_targets=sorted(sources.keys() - selected.keys()))
        save("gaps.json", result)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, label, help_text in (
        ("captures", "DIR", "recaptured directory"),
        ("draft", "FILE", "original review_owners.py draft"),
        ("candidates", "FILE", "selected candidates.csv"),
        ("work", "DIR", "offline extract_wave30part5.py output"),
        ("out", "NEWDIR", "new private review directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, metavar=label, help=help_text)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
