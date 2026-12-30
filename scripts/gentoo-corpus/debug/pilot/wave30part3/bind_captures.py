# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 3 notices to selected private GNU links, offline."""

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

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
import check_capture
import review_notices as notices
import review_owners as owners
from review_owners import parse, require, sha

# Original extract_wave30part3.py output, including revisions, targets,
# provenance, review notes and every excerpt and license text digest.
EXTRACTION = "36584c8f5b750f6f4038459771a2214e6c64eda1b4e7ca82e3d31e3ff6175c63"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]
output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    outside = 0
    for row in rows:
        label = f"candidates line {rows.line_num}"
        require(len(row) == len(HEADER) and all(row), f"{label}: incomplete row")
        cpv, cid, digest, name, output = row
        require(notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            outside += 1
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and owners.SHA.fullmatch(digest)
            and Path(name).name == name and name.endswith(".json")
            and name.isprintable() and "\\" not in name and "\0" not in output,
            f"{label}: invalid identity or record basename",
        )
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        records[name] = (cid, digest, output)
        ids.add(cid)
        hashes.add(digest)
    require(selected, "no wave30part3 candidates")
    return selected, outside


def checked(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"{root.name}: SHA-256 mismatch for {name}")
    return parse(raw)


def terms(flags):
    for key in ("LICENSE", "RESTRICT", "USE"):
        if key in flags:
            value = flags[key]
            require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                    f"invalid {key}")
    return owners.terms(flags)


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    inst = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    category, pf = cpv.split("/")
    identity = dict(cpv=cpv, target=cpv, CPV=cpv, CATEGORY=category, PF=pf, cp=package["cp"])
    require(inst["target"] == cpv and all(flags.get(k, v) == v for k, v in identity.items()),
            f"{cpv}: installed or effective target mismatch")
    require(
        isinstance(inst["packages"], list) and isinstance(inst.get("target_elf", []), list)
        and isinstance(inst["input_owners"], dict),
        f"{cpv}: invalid installed inventory",
    )
    installed = owners.unique((row["cpv"], row) for row in inst["packages"])
    inventory = {owner: terms(row) for owner, row in installed.items()}
    current = terms(flags)
    require(current["license"] == source["owners"][cpv]["license"],
            f"{cpv}: effective LICENSE differs from extraction")
    # A compile need not install the target. Check a pre-existing VDB row
    # before reproducing review_owners.scan's effective override.
    if cpv in installed:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed LICENSE or RESTRICT")
        if old["restrict"] is None:
            warnings.append(f"{cpv}: previous installation has unknown RESTRICT")
        if "USE" in installed[cpv] and "USE" in flags:
            require(sorted(installed[cpv]["USE"].split()) == sorted(flags["USE"].split()),
                    f"{cpv}: conflicting installed USE")
    inventory[cpv] = current
    if "A" in flags:
        archive = source["provenance"][cpv]["archive"]
        require(flags["A"].split() == [Path(archive).name], f"{cpv}: source A mismatch")
    for key in ("A", "USE"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key}")
    return inst, flags, inventory


def invocation(raw, cpv, label):
    args, env = raw["args"], raw.get("env", {})
    require(
        isinstance(args, list) and args and isinstance(env, dict)
        and all(isinstance(s, str) and s and "\0" not in s
                for s in [raw["argv0"], raw["cwd"], raw["output"], *args])
        and all(isinstance(s, str) and "\0" not in s for s in env.values())
        and isinstance(raw["inputs"], list) and isinstance(raw.get("response_files", []), list)
        and type(raw["output_size"]) is int,
        f"{label}: malformed link",
    )
    reason = check_capture.classify(raw, cpv)
    require(not reason, f"{label}: {reason}")
    # An absolute output can hide a probe working directory from classify().
    require(raw.get("role") != "configure-probe" and raw.get("ebuild_phase") != "configure"
            and not any(d in raw["cwd"] + "/" for d in check_capture.PROBE_DIRS),
            f"{label}: configure probe")
    # ld-capture.py records direct @ arguments in order. Never expand a
    # capture path against the host. The output may be inside the response.
    responses = [a[1:] for a in args if a.startswith("@") and len(a) > 1]
    require(responses == [item["path"] for item in raw.get("response_files", [])],
            f"{label}: inconsistent response files")
    # Use an empty default to distinguish a hidden -o from an explicit a.out.
    visible = output_path(["-o", "", *args])
    if not responses or (visible and not visible.startswith("@")):
        require(visible == raw["output"], f"{label}: inconsistent output argument")
    return responses


def links(root, cpv, records, package, inst, inventory):
    directory = root / "records/links-bfd"
    # review_notices.coverage reads unselected siblings to find duplicate bytes.
    require(directory.resolve(strict=True) == directory and directory.is_dir(),
            f"{cpv}: unsafe links directory")
    for path in directory.glob("*.json"):
        check_capture.regular(directory, path.name)
    shipped = {e["output_build_id"] for e in inst.get("target_elf", [])
               if e.get("output_build_id")}
    selected, sizes = {}, {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        raw = checked(directory, name, digest)
        responses = invocation(raw, cpv, label)
        case = owners.candidate(raw, cpv, inst["input_owners"], inventory, shipped)
        require(
            case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
            and raw.get("cp", package["cp"]) == package["cp"]
            and raw.get("record", name) == name,
            f"{label}: link identity mismatch",
        )
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == dict(case, record=name)
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")

        paths = case["input_owners"]
        inputs = raw["inputs"] + raw.get("response_files", [])
        require(len(paths) == len(inputs) and raw.get("input_owners", paths) == paths,
                f"{label}: duplicate path or conflicting owner map")
        for item in inputs:
            path = item["path"]
            owner = paths[path]
            real = item.get("real", "")
            require(type(item["size"]) is int and "\0" not in path
                    and isinstance(real, str) and "\0" not in real
                    and sizes.setdefault(item["sha256"], item["size"]) == item["size"],
                    f"{label}: invalid input {path!r}")
            require(owner and owner in inventory and item.get("owner", owner) == owner,
                    f"{label}: unresolved or conflicting owner for {path!r}")

        require(any(paths[i["path"]] == cpv for i in raw["inputs"]),
                f"{label}: no target-owned input")
        # "approved" is the notice reader's selection key. Omit roles and
        # attestations, including the resolver's suggested role.
        selected[digest] = dict(record=name, case_id=cid, output=output,
                                output_sha256=raw["output_sha256"], response_files=responses,
                                input_owners=paths, inputs=case["inputs"], evidence=case["evidence"])
    return selected


def check_owner(draft, cpv, owner, info):
    require(notices.CPV.fullmatch(owner) and (owner == cpv or owner not in draft["packages"]),
            f"{cpv}: invalid or cross-target owner {owner}")
    entry = draft["owners"][owner]
    require(entry["observations"][cpv] == info and entry["license"] == info["license"]
            and info["license"], f"{cpv}: inconsistent terms for {owner}")
    require("missing_restrict" not in entry and entry["notices"] == [] and all(entry[k] is False for k in (
        "redistributable", "notices_reviewed", "restrictions_reviewed"
    )), f"{owner}: expected unreviewed owner")
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['restrict']}")


def bind(captures, draft, selected, source):
    packages, observations, inventories = {}, {}, {}
    recipes, warnings, generators = [], [], []
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        inst, flags, inventory = metadata(root, cpv, package, source, warnings)
        inventories[cpv] = inventory
        chosen = links(root, cpv, rows, package, inst, inventory)
        packages[cpv] = dict(approved=chosen, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
        recipes.append(dict(cpv=cpv, effective=effective))
        used = {cpv}
        for digest, case in chosen.items():
            used.update(case["input_owners"].values())
            for path, proof in case["evidence"].items():
                if "possible_generators" in proof:
                    generators.append([cpv, digest, path, proof["possible_generators"]])
            if case["response_files"]:
                warnings.append(f"{cpv} {digest}: verify response expansion and output argument")
        for owner in sorted(used):
            info = inventory[owner]
            check_owner(draft, cpv, owner, info)
            observations.setdefault(owner, {})[cpv] = info

    # The global snapshot also covers inventories of targets outside this
    # part. A mixed draft need not come with those capture directories.
    snapshot = draft["snapshot"]
    require(owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    bound, base, unknown = {}, [], {}
    for owner, seen in sorted(observations.items()):
        # A known restriction in one installation cannot fill a missing one.
        known = {info["restrict"] for info in seen.values()} - {None}
        require(len(known) <= 1, f"{owner}: conflicting installed RESTRICT")
        missing = sorted(c for c, info in seen.items() if info["restrict"] is None)
        expression = next(iter(seen.values()))["license"]
        entry = dict(license=expression, redistributable=False)
        flags = {"LICENSE": expression}
        if missing:
            unknown[owner] = missing
        else:
            flags["RESTRICT"] = entry["restrict"] = known.pop()
        if owner in selected:
            entry.update(source["owners"][owner])
        else:
            base.append(dict(cpv=owner, flags=flags))
        bound[owner] = entry

    evidence = dict(
        review_required=True, packages=packages, owners=bound, observations=observations,
        snapshot=snapshot, snapshot_checked=complete, extractor_sha256={"owners.json": EXTRACTION},
        public_revision=source["public_revision"], source_revision=source["source_revision"],
        part=source["part"], provenance={c: source["provenance"][c] for c in selected},
    )
    gaps = dict(
        shared_owners=[r["cpv"] for r in base], unknown_restrict=unknown,
        generator_hints=generators, unselected_targets=sorted(source["owners"].keys() - selected.keys()),
        snapshot_checked=complete, warnings=warnings,
    )
    return evidence, recipes, base, gaps


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    source = checked(work, "owners.json", EXTRACTION)
    sources = work / "sources"
    require(sources.resolve(strict=True) == sources and sources.is_dir(), "unsafe sources directory")
    raw_csv, raw_draft = args.candidates.read_bytes(), args.draft.read_bytes()
    selected, outside = selection(raw_csv, source["owners"])
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps = bind(captures, parse(raw_draft), selected, source)
    evidence.update(draft_sha256=sha(raw_draft), candidates_sha256=sha(raw_csv))
    gaps["outside_part_rows"] = outside

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        dest = Path(tmp) / "private"
        dest.mkdir(mode=0o700)

        def save(name, data):
            path = dest / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        report = notices.review(argparse.Namespace(
            captures=captures, recipes=save("recipes.json", recipes),
            base_recipes=save("base-recipes.json", base), evidence=save("evidence.json", evidence),
            sources=sources, public_part=None, out=dest / "notice-stage",
        ))
        expected = set(gaps["shared_owners"]) | gaps["unknown_restrict"].keys()
        require(report["review_required"] is True and set(report["uncovered"]) == expected
                and all(o["redistributable"] is False for o in report["owners"].values()),
                "unexpected notice coverage")
        unknown = {f"{c}: unknown RESTRICT" for c in gaps["unknown_restrict"]}
        for issue in report["issues"]:
            require(issue.partition(":")[0] in gaps["shared_owners"] or issue in unknown, issue)
        gaps["warnings"].extend(report.pop("warnings"))
        save("gaps.json", {**report, **gaps})
        require(not os.path.lexists(args.out), "output must be new")
        dest.rename(args.out)
    return int(bool(report["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for key, help_text in (
        ("captures", "recaptured directory containing category__pf directories"),
        ("draft", "original review_owners.py JSON"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "extract_wave30part3.py output with owners.json and sources/"),
        ("out", "new private directory"),
    ):
        parser.add_argument("--" + key, type=Path, required=True, help=help_text)
    os.umask(0o077)
    try:
        status = stage(parser.parse_args())
    except (OSError, ValueError, KeyError, TypeError, AttributeError, csv.Error, RuntimeError) as exc:
        parser.error(str(exc))
    if status:
        print("Private notice draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
