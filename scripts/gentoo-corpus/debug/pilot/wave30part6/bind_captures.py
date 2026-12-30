# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 6 notice evidence to private GNU link candidates offline."""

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
import review_notices
import review_owners
from review_owners import parse, require, sha

output_path = runpy.run_path(str(DEBUG.parent / "ld-capture.py"))["output_path"]

# extract_wave30part6.py at dc319af5eb36. The pin covers both revisions,
# the eleven CPVs, all member and excerpt digests and the exception notes.
EXTRACTION = "e10bad7b05d3cc429913afd7ab22ce0bd013453e67f0e10b39512f980a7a896f"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]

# configurations.parquet at the extractor's source revision. Each of these
# configurations selects a single archive. Yasm also has a test build.
COMMON_USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
EXTRA_USE = {
    "app-editors/jupp-3.1_p41-r1": ("ncurses",),
    "dev-lang/yasm-1.3.0-r2": ("nls", "nls test"),
    "dev-libs/libelf-0.8.13-r4": ("nls",),
    "net-mail/mpop-1.4.21": ("nls ssl",),
    "net-misc/pen-0.34.1-r1": ("ssl",),
}


def configurations(cpv):
    return [sorted((COMMON_USE + " " + extra).split()) for extra in EXTRA_USE.get(cpv, ("",))]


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
        require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
                and "\0" not in output, f"{label}: invalid link identity")
        require(Path(name).name == name and name.endswith(".json") and name.isprintable()
                and "\\" not in name, f"{label}: expected a record basename")
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in digests,
                f"{label}: duplicate selection")
        ids.add(cid)
        digests.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave30part6 candidates")
    return selected, outside


def checked_json(root, name, expected):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == expected, f"SHA-256 mismatch: {name}")
    return parse(raw)


def terms(row):
    if "RESTRICT" in row:
        value = row["RESTRICT"]
        require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                "invalid RESTRICT")
    return review_owners.terms(row)


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    installed = checked_json(root, "records/installed.json", package["installed_sha256"])
    flags = checked_json(root, "effective.json", package["effective_sha256"])
    category, pf = cpv.split("/")
    require(installed["target"] == cpv and flags.get("cpv", cpv) == cpv
            and flags.get("CATEGORY", category) == category and flags.get("PF", pf) == pf,
            f"{cpv}: wrong installed or effective target")
    require(isinstance(installed["packages"], list) and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list), f"{cpv}: invalid inventory")
    inventory = review_owners.unique((row["cpv"], terms(row)) for row in installed["packages"])
    current = terms(flags)
    require(current["license"] == source["owners"][cpv]["license"],
            f"{cpv}: effective LICENSE differs from extraction")
    # A compile-only target may also have an older installation. Never use
    # that installation to supply a missing field in the compile environment.
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    archive = Path(source["archives"][cpv]["path"]).name
    # collect.py may return [] when it cannot resolve SRC_URI. An installed
    # list is a cross-check only, never a substitute for compile-phase A.
    require(installed.get("target_distfiles", []) in ([], [archive]),
            f"{cpv}: installed distfiles differ from extraction")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    if os.path.lexists(root / "archives"):
        lines = check_capture.regular(root, "archives").read_text().splitlines()
        require(lines and all(line.split() == [archive] for line in lines),
                f"{cpv}: conflicting compile archives")
    if "A" in flags:
        require(flags["A"].split() == [archive], f"{cpv}: source A mismatch")
    if "USE" in flags:
        require(sorted(flags["USE"].split()) in configurations(cpv), f"{cpv}: source USE mismatch")
    for key in ("A", "USE"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def invocation(record, cpv, label):
    args = record["args"]
    env = record.get("env", {})
    require(isinstance(args, list) and args and isinstance(env, dict)
            and all(isinstance(s, str) and s and "\0" not in s
                    for s in (record["argv0"], record["cwd"], record["output"], *args))
            and all(isinstance(s, str) and "\0" not in s for s in env.values()),
            f"{label}: invalid linker arguments or environment")
    path = os.path.join(record["cwd"], record["output"])
    normalized = os.path.normpath(path)
    reason = check_capture.classify(record, cpv)
    if not reason and path != normalized:
        reason = check_capture.classify(dict(record, output=normalized), cpv)
    require(reason is None, f"{label}: {reason}")
    require(record.get("ebuild_phase") != "configure" and record.get("role") != "configure-probe",
            f"{label}: configure probe")
    require(type(record["output_size"]) is int, f"{label}: invalid output size")

    # The shim records direct @files in argument order. Do not open any
    # captured argument on this host. An empty default distinguishes an
    # absent -o (possibly inside a response file) from an explicit a.out.
    responses = record.get("response_files", [])
    require([item["path"] for item in responses]
            == [a[1:] for a in args if a.startswith("@") and len(a) > 1],
            f"{label}: response files differ from arguments")
    explicit = output_path(["-o", "", *args])
    require((responses and not explicit) or explicit == record["output"],
            f"{label}: inconsistent output argument")


def links(root, cpv, selected, package, installed, inventory, warnings):
    folder = root / "records/links-bfd"
    # review_notices.coverage reads all JSON siblings to detect duplicate raw records.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links folder")
    for path in folder.glob("*.json"):
        check_capture.regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    bound, sizes = {}, {}
    for name, (cid, digest, output) in sorted(selected.items()):
        label = f"{cpv} {name}"
        raw = checked_json(folder, name, digest)
        invocation(raw, cpv, label)
        case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
        case["record"] = name
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("cp", package["cp"]) == package["cp"], f"{label}: identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == case
                and original["owners_reviewed"] is False, f"{label}: stale or edited candidate")
        mapping = case["input_owners"]
        responses = raw.get("response_files", [])
        inputs = raw["inputs"] + responses
        require(len(mapping) == len(inputs) and raw.get("input_owners", mapping) == mapping,
                f"{label}: duplicate paths or conflicting owner map")
        for item in inputs:
            path, size = item["path"], item["size"]
            real = item.get("real", "")
            require(type(size) is int and sizes.setdefault(item["sha256"], size) == size
                    and "\0" not in path and isinstance(real, str) and "\0" not in real,
                    f"{label}: invalid input {path!r}")
            owner = mapping[path]
            require(owner in inventory and item.get("owner", owner) == owner,
                    f"{label}: unresolved or conflicting owner for {path!r}")
            if "possible_generators" in case["evidence"][path]:
                warnings.append(f"{label}: verify generator {owner} for {path!r}")
        require(any(mapping[i["path"]] == cpv for i in raw["inputs"]),
                f"{label}: no target-owned input")
        if responses:
            warnings.append(f"{label}: verify response expansion separately")
        # The notice reviewer calls this selection "approved". Omit roles
        # and attestations, even for a suggested match to an installed ELF.
        bound[digest] = {k: case[k] for k in (
            "case_id", "record", "cwd", "output", "inputs", "input_owners", "evidence"
        )}
        bound[digest]["output_sha256"] = raw["output_sha256"]
        bound[digest]["response_files"] = [item["path"] for item in responses]
    return bound


def owner_terms(draft, cpv, owner, info):
    require(review_notices.CPV.fullmatch(owner) and (owner == cpv or owner not in draft["packages"]),
            f"{cpv}: invalid or cross-target owner {owner}")
    row = draft["owners"][owner]
    require(row["observations"][cpv] == info and row["license"] == info["license"]
            and info["license"], f"{cpv}: inconsistent terms for {owner}")
    require(row["notices"] == [] and "missing_restrict" not in row and all(row[k] is False for k in (
        "redistributable", "notices_reviewed", "restrictions_reviewed"
    )), f"{owner}: expected unreviewed owner")
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['blocked']}")
    result = {"license": info["license"], "redistributable": False}
    if info["restrict"] is not None:
        result["restrict"] = info["restrict"]
    return result


def bind(captures, draft, selected, source):
    packages, owners, inventories = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        installed, effective, inventory = metadata(root, cpv, package, source, warnings)
        inventories[cpv] = inventory
        cases = links(root, cpv, records, package, installed, inventory, warnings)
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        recipes.append(dict(cpv=cpv, effective=effective))
        used = {cpv}
        for case in cases.values():
            used.update(case["input_owners"].values())
        for owner in sorted(used):
            entry = owner_terms(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                owners[cpv] = {**source["owners"][cpv], **entry}
            else:
                require(owners.setdefault(owner, entry) == entry,
                        f"{owner}: conflicting installed terms")
                base[owner] = {k.upper(): entry[k] for k in ("license", "restrict") if k in entry}

    # review_owners hashes the inventories of every draft CPV, including
    # captures from other parts which may not be available here.
    complete = selected.keys() == draft["packages"].keys()
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid draft snapshot")
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale draft snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    evidence = {k: source[k] for k in ("source_revision", "public_revision", "part")}
    evidence.update(review_required=True, packages=packages, owners=owners, snapshot=snapshot,
                    archives={c: source["archives"][c] for c in packages},
                    extractor_sha256={"evidence.json": EXTRACTION})
    gaps = dict(snapshot_checked=complete, warnings=warnings, shared_owners=sorted(base),
                unknown_restrict=sorted(c for c in owners if "restrict" not in owners[c]),
                unselected_targets=sorted(source["owners"].keys() - selected.keys()))
    return evidence, recipes, [dict(cpv=c, flags=base[c]) for c in sorted(base)], gaps


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    captures = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    require(not any(args.out.resolve().is_relative_to(root) for root in (captures, work)),
            "output inside inputs")
    for path in (args.candidates, args.draft):
        require(path.is_file() and not path.is_symlink(), f"expected regular file: {path.name}")
    source = checked_json(work, "evidence.json", EXTRACTION)
    csv_data = args.candidates.read_bytes()
    selected, outside = selection(csv_data, source["owners"])
    raw = args.draft.read_bytes()
    evidence, recipes, base, gaps = bind(captures, parse(raw), selected, source)
    evidence.update(draft_sha256=sha(raw), candidates_sha256=sha(csv_data))
    for cpv in selected:
        owner = evidence["owners"][cpv]
        for item in [*owner["upstream"], *owner["texts"].values()]:
            check_capture.regular(work / "sources", item["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp)

        def save(name, value):
            path = private / name
            data = json.dumps(value, indent=2, sort_keys=True, allow_nan=False)
            path.write_text(data + "\n", encoding="utf-8")
            return path

        review = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        # Only absent restrictions and the deliberately unfilled shared
        # notices can be outstanding. Never install a stale coverage result.
        unknown = {f"{c}: unknown RESTRICT" for c in gaps["unknown_restrict"]}
        for issue in review["issues"]:
            require(issue in unknown or issue.partition(":")[0] in gaps["shared_owners"], issue)
        require(set(review["uncovered"]) == set(gaps["shared_owners"] + gaps["unknown_restrict"])
                and review["review_required"] is True
                and all(o["redistributable"] is False for o in review["owners"].values()),
                "unexpected notice review result")
        review["warnings"].extend(gaps.pop("warnings"))
        save("gaps.json", dict(review, **gaps, outside_part_rows=outside))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(review["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, kind, help_text in (
        ("captures", "DIR", "recaptured directory"),
        ("draft", "FILE", "unedited review_owners.py draft"),
        ("candidates", "FILE", "selected CSV with header " + ",".join(HEADER)),
        ("work", "DIR", "extract_wave30part6.py output directory"),
        ("out", "NEWDIR", "new private review directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, metavar=kind, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError, csv.Error) as exc:
        parser.error(str(exc))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
