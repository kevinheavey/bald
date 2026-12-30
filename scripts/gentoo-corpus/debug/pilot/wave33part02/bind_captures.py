# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 33 part 02 notices to selected local GNU captures for private review."""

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
from check_capture import PROBE, PROBE_DIRS, regular
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
import review_notices
import review_owners
from review_owners import parse, require, sha

# Exact extract_wave33part02.py outputs, independently pinned in test_wave33part02.py.
EXTRACTOR = {
    "owners.json": "1f3635e034d97df9b37b6458ed03863adf7e8421c7306fb802ca7a50d1801f17",
    "provenance.json": "6af6a27b55d8bb9387025e1d96e6740a1772fcb87a42a57bf9383e32bb51ae36",
}

# The extractor records the hash of configurations.parquet but doesn't copy it
# to --work. The pinned integration test compares this projection to all ten rows.
COMMON = "abi_x86_64 amd64 elibc_glibc kernel_linux"
USE = {
    "app-admin/gam-server-0.1.10-r3": (COMMON,),
    "games-strategy/julius-1.7.0": (COMMON, COMMON + " test"),
    "media-gfx/ttfautohint-1.8.4-r4": (COMMON,),
    "media-plugins/calf-0.90.8": (COMMON + " cpu_flags_x86_sse", COMMON + " cpu_flags_x86_sse test"),
    "media-sound/sox-14.7.0.9": (COMMON + " ffmpeg openmp", COMMON + " ffmpeg openmp png"),
    "media-video/noad-0.8.8-r1": (COMMON + " ffmpeg",),
    "sci-visualization/fityk-1.3.2-r1": (COMMON + " lua_single_target_lua5-1 readline",),
}


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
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
                and name.endswith(".json") and Path(name).name == name
                and name.isprintable() and "\\" not in name and "\0" not in output,
                f"{label}: invalid case ID, digest, record basename or output")
        package = selected.setdefault(cpv, {})
        require(cid not in ids and digest not in hashes and name not in package,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        package[name] = (cid, digest, output)
    require(selected, "no wave33part02 candidates")
    return selected, outside


def checked(root, name, digest):
    raw = regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {name}")
    return parse(raw)


def identity(cpv, row):
    category, pf = cpv.split("/")
    expected = dict(cp=review_owners.cp(cpv), cpv=cpv, CPV=cpv, target=cpv, CATEGORY=category, PF=pf)
    require(all(row.get(k, v) == v for k, v in expected.items()), f"{cpv}: inconsistent identity")


def terms(row):
    for key in ("LICENSE", "RESTRICT"):
        if key in row:
            value = row[key]
            require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                    f"invalid {key}")
    return review_owners.terms(row)


def metadata(root, cpv, package, source, archives, warnings):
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
            f"{cpv}: wrong installed target or invalid inventory")
    identity(cpv, flags)
    current = terms(flags)
    require(current["license"] == source["license"], f"{cpv}: effective LICENSE mismatch")
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in inst["packages"])
    # The target might also have an older VDB entry. Never take a restriction
    # from that installation to fill a hole in this compile's effective flags.
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current
    files = sorted(Path(path).name for path in archives)
    for key, choices in (("A", [files]), ("USE", [sorted(use.split()) for use in USE[cpv]])):
        if key in flags:
            require(sorted(flags[key].split()) in choices, f"{cpv}: source {key} mismatch")
        else:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return inst, effective, inventory


def check_link(raw, cpv, label, warnings):
    identity(cpv, raw)
    invocation(raw, cpv, label)
    # The shared classifiers use the spelled output joined to cwd. Also
    # check the normalized path and cwd itself when output is absolute.
    full = posixpath.normpath(posixpath.join(raw["cwd"], raw["output"]))
    require(raw.get("role") != "configure-probe" and raw.get("ebuild_phase") != "configure"
            and full.lstrip("/") != "dev/null" and not PROBE.fullmatch(posixpath.basename(full))
            and not any(d in raw["cwd"] + "/" or d in full for d in PROBE_DIRS),
            f"{label}: configure probe")
    responses = [item["path"] for item in raw.get("response_files", [])]
    if responses:
        args = raw["args"]
        require(responses == [a[1:] for a in args if a.startswith("@") and len(a) > 1],
                f"{label}: response order mismatch")
        # Never open captured @paths here. Seed the parser with the recorded
        # output in case only a response file specifies -o.
        require(output_path(["-o", raw["output"], *args]) == raw["output"],
                f"{label}: conflicting output argument")
        warnings.append(f"{label}: verify response file expansion separately")
    return responses


def links(root, package, rows, inst, inventory, warnings, sizes):
    cpv = inst["target"]
    folder = root / "records/links-bfd"
    # The notice reader hashes siblings too, to detect duplicate records.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links-bfd")
    for path in folder.glob("*.json"):
        regular(folder, path.name)
    shipped = {e["output_build_id"] for e in inst.get("target_elf", []) if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        raw = checked(folder, name, digest)
        responses = check_link(raw, cpv, label, warnings)
        case = review_owners.candidate(raw, cpv, inst["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == raw.get("case_id", cid) and case["output"] == output
                and raw.get("record", name) == name and raw.get("capture_sha256", digest) == digest,
                f"{label}: link identity mismatch")
        candidate = package["candidates"].get(digest)
        require(candidate == dict(case, record=name) and candidate["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited candidate")
        mapping = case["input_owners"]
        inputs = raw["inputs"] + raw.get("response_files", [])
        require(len(mapping) == len(inputs) and raw.get("input_owners", mapping) == mapping,
                f"{label}: duplicate input path or conflicting owners")
        for item in inputs:
            path, size = item["path"], item["size"]
            real = item.get("real", path)
            owner = mapping[path]
            require(type(size) is int and sizes.setdefault(item["sha256"], size) == size
                    and "\0" not in path and isinstance(real, str) and real and "\0" not in real,
                    f"{label}: invalid input {path!r}")
            require(owner and owner in inventory and item.get("owner", owner) == owner,
                    f"{label}: unresolved or conflicting owner for {path!r}")
            if "possible_generators" in case["evidence"][path]:
                warnings.append(f"{label}: verify generator {owner} for {path!r}")
        # 'approved' selects digests in review_notices. Never supply a role.
        selected[digest] = {
            "record": name, "case_id": cid, "output": output, "output_sha256": raw["output_sha256"],
            "inputs": case["inputs"], "response_files": responses,
            "input_owners": mapping, "evidence": case["evidence"],
        }
    return selected


def notice_owners(observations, selected, sources):
    """Keep shared notices open and preserve gaps across installations."""
    owners, base, unknown = {}, [], {}
    for owner, rows in sorted(observations.items()):
        # owner_terms checked each LICENSE against the draft's single expression.
        known = {r["restrict"] for r in rows.values() if "restrict" in r}
        require(len(known) <= 1, f"{owner}: conflicting installed RESTRICT")
        entry = next(iter(rows.values())).copy()
        missing = sorted(c for c, row in rows.items() if "restrict" not in row)
        if missing:
            unknown[owner] = missing
            entry.pop("restrict", None)
        if owner in selected:
            entry.update(sources[owner])
        else:
            flags = {k.upper(): entry[k] for k in ("license", "restrict") if k in entry}
            base.append(dict(cpv=owner, flags=flags))
        owners[owner] = entry
    return owners, base, unknown


def bind(captures, draft, selected, sources, provenance):
    packages, inventories, observations, sizes = {}, {}, {}, {}
    recipes, warnings, unselected_code = [], [], {}
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        package = draft["packages"][cpv]
        archives = provenance["targets"][cpv]["archives"]
        inst, effective, inventory = metadata(root, cpv, package, sources[cpv], archives, warnings)
        inventories[cpv] = inventory
        cases = links(root, package, rows, inst, inventory, warnings, sizes)
        used = {cpv}
        for case in cases.values():
            used.update(case["input_owners"].values())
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
            "archives": {p: {"sha256": a["sha256"], "size": a["size"]} for p, a in archives.items()},
        }
        recipes.append(dict(cpv=cpv, effective=effective))
        unselected_code[cpv] = {p: a["unselected_code"] for p, a in archives.items()}

    # The original checksum covers every target's full inventory. A mixed
    # batch can refer to other parts whose private files aren't available.
    complete = selected.keys() == draft["packages"].keys()
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    if complete:
        body = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([body, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    owners, base, unknown = notice_owners(observations, selected, sources)
    evidence = {
        "review_required": True, "owners": owners, "packages": packages,
        "snapshot": snapshot, "extractor_sha256": EXTRACTOR,
        "source_revision": provenance["source"], "public_revision": provenance["public"],
        "part": provenance["part"],
    }
    gaps = {
        "shared_owners": [r["cpv"] for r in base], "unknown_restrict": unknown,
        "snapshot_checked": complete, "unselected_targets": sorted(sources.keys() - selected.keys()),
        "unselected_code": unselected_code, "warnings": warnings,
    }
    return evidence, recipes, base, gaps


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    captures = args.captures.resolve(strict=True)
    work = args.work.resolve(strict=True)
    sources = checked(work, "owners.json", EXTRACTOR["owners.json"])["owners"]
    provenance = checked(work, "provenance.json", EXTRACTOR["provenance.json"])
    csv_data = regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(csv_data, sources)
    draft = regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    evidence, recipes, base, gaps = bind(captures, parse(draft), selected, sources, provenance)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(csv_data))
    for cpv in selected:
        owner = sources[cpv]
        for ref in [*owner["upstream"], *owner["texts"].values()]:
            regular(work / "sources", ref["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        report = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = set(gaps["unknown_restrict"])
        missing = {f"{c}: unknown RESTRICT" for c in unknown}
        for issue in report["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(report["review_required"] is True and set(report["uncovered"]) == shared | unknown
                and report["owners"].keys() == evidence["owners"].keys()
                and all(o["redistributable"] is False for o in report["owners"].values()),
                "unexpected notice review result")
        report["warnings"].extend(gaps.pop("warnings"))
        report.update(gaps, outside_part_rows=outside)
        save("gaps.json", report)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(report["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for option, help_text in (
        ("captures", "private recaptured directory"),
        ("draft", "unedited review_owners.py draft JSON"),
        ("candidates", "UTF-8 CSV with header " + ",".join(HEADER)),
        ("work", "extract_wave33part02.py output directory"),
        ("out", "new private directory for evidence, staged notices and gaps"),
    ):
        parser.add_argument("--" + option, type=Path, required=True, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, csv.Error, RuntimeError) as error:
        parser.error(str(error))
    if status:
        print("Private draft has unresolved notice issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
