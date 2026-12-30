# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 33 part 01 notices to selected private GNU links, offline."""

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
import check_capture
import review_notices
import review_owners
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from review_owners import parse, require, sha

# Exact extract_wave33part01.py output, including both revisions, all seven
# owner entries, excerpt hashes, archive inventories and Gentoo files.
EXTRACTION = "30343561ddc49fb6c508f2ad57bc40f9d95541ad07023ca7d86bc7237ccb461d"

# configurations.parquet at the extractor's source revision. The extractor
# records the archives, but not these nine USE rows. Both variants of each
# multi-configuration package use the same files.
COMMON = "abi_x86_64 amd64 elibc_glibc kernel_linux"
XINE = COMMON + " X alsa css mmap nls xv"
USE = {
    "app-admin/fam-2.7.0_p17_p3": (COMMON,),
    "app-dicts/eblook-1.6.1_p16-r1": (COMMON,),
    "media-gfx/icoutils-0.32.3-r1": (COMMON + " nls",),
    "media-libs/xine-lib-1.2.13-r5": (XINE, XINE + " imagemagick"),
    "media-sound/din-58.1": (COMMON + " alsa",),
    "media-video/blinkentools-2.9-r1": (COMMON,),
    "sci-geosciences/gpsbabel-1.9.0-r1": (COMMON, COMMON + " test"),
}


def selection(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, hashes = {}, set(), set()
    outside = 0
    for fields in rows:
        label = f"candidates line {rows.line_num}"
        require(len(fields) == len(HEADER) and all(fields), f"{label}: incomplete row")
        cpv, cid, digest, name, output = fields
        require(review_notices.CPV.fullmatch(cpv), f"{label}: invalid CPV")
        if cpv not in targets:
            outside += 1
            continue
        require(re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
                and Path(name).name == name and Path(name).suffix == ".json" and name.isprintable()
                and "\\" not in name and "\0" not in output, f"{label}: invalid identity")
        records = selected.setdefault(cpv, {})
        require(cid not in ids and digest not in hashes and name not in records,
                f"{label}: duplicate selection")
        records[name] = (cid, digest, output)
        ids.add(cid)
        hashes.add(digest)
    require(selected, "no wave33part01 candidates")
    return selected, outside


def verified(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {name}")
    return parse(raw)


def identity(data, cpv):
    category, pf = cpv.split("/")
    expected = dict(cpv=cpv, CPV=cpv, target=cpv, CATEGORY=category, PF=pf,
                    cp=review_owners.cp(cpv))
    require(all(data.get(k, v) == v for k, v in expected.items()), f"{cpv}: target mismatch")


def terms(flags):
    if "RESTRICT" in flags:
        value = flags["RESTRICT"]
        require(isinstance(value, str) and "\0" not in value and (not value or value.strip()),
                "invalid RESTRICT")
    return review_owners.terms(flags)


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected original ownership draft")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no build status")
    installed = verified(root, "records/installed.json", package["installed_sha256"])
    flags = verified(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv and isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict), f"{cpv}: invalid installed metadata")
    identity(flags, cpv)
    inventory = review_owners.unique((row["cpv"], terms(row)) for row in installed["packages"])
    current = terms(flags)
    require(current["license"] == source["owners"][cpv]["license"],
            f"{cpv}: effective LICENSE differs from extraction")
    # A compile need not install anything. Never fill a missing compile field
    # from a previously installed copy, even one with the exact same CPV.
    if cpv in inventory:
        old = inventory[cpv]
        require(not old["blocked"] and old["license"] == current["license"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current
    archives = sorted(Path(name).name for name in source["archives"][cpv])
    for key, choices in (("A", [archives]), ("USE", [sorted(s.split()) for s in USE[cpv]])):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
        else:
            require(sorted(flags[key].split()) in choices, f"{cpv}: source {key} mismatch")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def check_inputs(record, case, sizes, label, warnings):
    owners = case["input_owners"]
    items = record["inputs"] + record.get("response_files", [])
    require(len(owners) == len(items) and record.get("input_owners", owners) == owners,
            f"{label}: duplicate paths or conflicting owner map")
    aliases = {}
    output = os.path.normpath(os.path.join(record["cwd"], record["output"]))
    for item in items:
        path, size, digest = item["path"], item["size"], item["sha256"]
        owner = owners[path]
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        # Use only guest spellings. Keep aliases in the evidence, but a single
        # resolved path within one link cannot identify two different inputs.
        absolute = os.path.normpath(os.path.join(record["cwd"], path))
        real = item.get("real", absolute)
        require("error" not in item and type(size) is int and sizes.setdefault(digest, size) == size
                and "\0" not in path and isinstance(real, str) and "\0" not in real
                and real.startswith("/") and os.path.normpath(real) == real
                and output not in (absolute, real)
                and aliases.setdefault(real, (digest, owner)) == (digest, owner),
                f"{label}: invalid or conflicting input {path!r}")
        if "possible_generators" in case["evidence"][path]:
            warnings.append(f"{label}: verify generator {owner} for {path!r}")


def links(root, cpv, rows, package, installed, inventory, warnings):
    folder = root / "records/links-bfd"
    # review_notices.coverage also reads siblings to detect duplicate captures.
    require(folder.resolve(strict=True) == folder and folder.is_dir(), f"{cpv}: unsafe links")
    for path in folder.glob("*.json"):
        check_capture.regular(folder, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected, sizes = {}, {}
    for name, (cid, digest, output) in sorted(rows.items()):
        label = f"{cpv} {name}"
        record = verified(folder, name, digest)
        identity(record, cpv)
        invocation(record, cpv, label)  # Includes check_capture.classify and the shim parser.
        identity(record.get("env", {}), cpv)
        cwd = record["cwd"]
        full = os.path.normpath(os.path.join(cwd, record["output"]))
        require(record.get("role") not in ("configure-probe", "probe")
                and record.get("ebuild_phase") != "configure" and full != "/dev/null"
                and not any(p in cwd + "/" or p in full for p in check_capture.PROBE_DIRS),
                f"{label}: configure probe")
        responses = [item["path"] for item in record.get("response_files", [])]
        require(responses == [a[1:] for a in record["args"] if a.startswith("@") and len(a) > 1],
                f"{label}: response order mismatch")
        if responses:
            # If -o is only in a response, keep the recorded output as the
            # parser's default. Never expand a guest path on the review host.
            visible = output_path(["-o", output, *record["args"]])
            require(visible == output, f"{label}: inconsistent output argument")
            warnings.append(f"{label}: verify response expansion and output")
        case = review_owners.candidate(record, cpv, installed["input_owners"], inventory, shipped)
        require(case["case_id"] == cid == record.get("case_id", cid)
                and case["output"] == output and record.get("record", name) == name,
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(original == dict(case, record=name) and original["owners_reviewed"] is False
                and name not in package["excluded"], f"{label}: stale or edited candidate")
        owners = case["input_owners"]
        check_inputs(record, case, sizes, label, warnings)
        require(any(owners[i["path"]] == cpv for i in record["inputs"]),
                f"{label}: no target-owned input")
        # 'approved' is the notice reader's selection key. Omit roles and decisions.
        selected[digest] = dict(record=name, case_id=cid, output=output, cwd=cwd,
                                output_sha256=record["output_sha256"], inputs=case["inputs"],
                                input_owners=owners, response_files=responses, evidence=case["evidence"])
    return selected


def source_gaps(source, cpv):
    """Keep the extractor's file-level findings distinct from linked membership."""
    def gaps(rows):
        return {name: item["gap"] for name, item in rows.items() if "gap" in item}

    return {
        "archives": {name: gaps(row["members"]) for name, row in source["archives"][cpv].items()},
        "gentoo": gaps(source["gentoo"][cpv]),
    }


def bind(captures, draft, selected, source):
    packages, inventory, owners, unknown = {}, {}, {}, {}
    recipes, warnings = [], []
    for cpv, rows in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        installed, flags, inventory[cpv] = metadata(root, cpv, package, source, warnings)
        cases = links(root, cpv, rows, package, installed, inventory[cpv], warnings)
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        observations = {owner: inventory[cpv][owner] for owner in sorted(used)}
        packages[cpv] = dict(approved=cases, observations=observations,
                             installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        recipes.append(dict(cpv=cpv, effective=flags))
        for owner, info in observations.items():
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: expected unedited terms")
            row = owner_terms(draft, cpv, owner, info)
            if "restrict" not in row:
                unknown.setdefault(owner, []).append(cpv)
            if owner == cpv:
                owners[cpv] = {**source["owners"][cpv], **row}
            else:
                shared = owners.setdefault(owner, {})
                for key, value in row.items():
                    require(shared.setdefault(key, value) == value,
                            f"{owner}: conflicting installed {key}")

    # A known value in a different build cannot cover an unknown observation.
    for owner in unknown:
        owners[owner].pop("restrict", None)
    base = []
    for cpv in sorted(owners.keys() - selected.keys()):
        flags = {key.upper(): owners[cpv][key] for key in ("license", "restrict") if key in owners[cpv]}
        base.append(dict(cpv=cpv, flags=flags))
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventory], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")
    evidence = dict(review_required=True, packages=packages, owners=owners, snapshot=snapshot,
                    extractor_sha256={"evidence.json": EXTRACTION},
                    source_revision=source["source_revision"], public_revision=source["public_revision"],
                    part=source["part"])
    gaps = dict(shared_owners=[row["cpv"] for row in base], unknown_restrict=unknown,
                snapshot_checked=complete, unselected_targets=sorted(source["owners"].keys() - selected.keys()),
                source_gaps={cpv: source_gaps(source, cpv) for cpv in selected})
    return evidence, recipes, base, gaps, warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    source = verified(work, "evidence.json", EXTRACTION)
    candidates = check_capture.regular(args.candidates.parent.resolve(), args.candidates.name).read_bytes()
    selected, outside = selection(candidates, source["owners"])
    draft = check_capture.regular(args.draft.parent.resolve(), args.draft.name).read_bytes()
    captures = args.captures.resolve(strict=True)
    evidence, recipes, base, gaps, warnings = bind(captures, parse(draft), selected, source)
    evidence.update(draft_sha256=sha(draft), candidates_sha256=sha(candidates))
    for cpv in selected:
        owner = source["owners"][cpv]
        for item in [*owner["upstream"], *owner["texts"].values()]:
            check_capture.regular(work / "sources", item["path"])

    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, data):
            path = private / name
            path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        # The reviewer verifies every selected excerpt and license text against
        # the pinned evidence. Its --public-part refers to a different manifest.
        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        shared = set(gaps["shared_owners"])
        unknown = {f"{cpv}: unknown RESTRICT" for cpv in gaps["unknown_restrict"]}
        expected = shared | gaps["unknown_restrict"].keys()
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in unknown, issue)
        require(result["review_required"] is True and result["uncovered"].keys() == expected
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        save("gaps.json", dict(result, outside_part_rows=outside, **gaps))
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, help_text in (
        ("captures", "recaptured root"), ("draft", "original review_owners.py draft"),
        ("candidates", "selected candidates.csv"), ("work", "extract_wave33part01.py output"),
        ("out", "new private directory"),
    ):
        parser.add_argument("--" + name, required=True, type=Path, help=help_text)
    args = parser.parse_args()
    os.umask(0o077)
    try:
        status = stage(args)
    except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError, csv.Error) as error:
        parser.error(str(error))
    if status:
        print("Private draft has unresolved issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    raise SystemExit(main())
