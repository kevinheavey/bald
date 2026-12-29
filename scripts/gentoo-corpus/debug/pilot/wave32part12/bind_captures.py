"""Bind wave 32 part 12 notices to private, unreviewed capture candidates."""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import check_capture
import review_notices
import review_owners
from review_owners import parse, require, sha

# Byte pin from test_wave32part12.py at 11022a6d93d38639ae54d55cdecdd763ba5affd4.
# Covers the target set, both revisions, archive inventories and every notice ref.
EXTRACTION = "900e1e3d2d0f0ef3b5bffe4943b298943db9d2a3ededf02344308697086faa33"
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def select(data, targets):
    rows = csv.reader(io.StringIO(data.decode("utf-8"), newline=""), strict=True)
    require(next(rows, None) == HEADER, "expected " + ",".join(HEADER))
    selected, ids, digests = {}, set(), set()
    for fields in rows:
        require(len(fields) == len(HEADER), f"bad CSV row {rows.line_num}")
        cpv, cid, digest, name, output = fields
        require(review_notices.CPV.fullmatch(cpv), f"bad CPV on row {rows.line_num}")
        if cpv not in targets:
            continue
        require(
            re.fullmatch("[0-9a-f]{24}", cid)
            and review_owners.SHA.fullmatch(digest)
            and name.endswith(".json")
            and name.isprintable()
            and Path(name).name == name
            and "\\" not in name
            and output
            and "\0" not in output,
            f"invalid candidate on row {rows.line_num}",
        )
        require(cid not in ids and digest not in digests, f"duplicate selection {cid}")
        ids.add(cid)
        digests.add(digest)
        selected.setdefault(cpv, {})[digest] = dict(zip(HEADER, fields, strict=True))
    require(selected, "no wave32part12 candidates")
    return selected


def checked_json(root, name, expected):
    data = check_capture.regular(root, name).read_bytes()
    require(sha(data) == expected, f"SHA-256 mismatch: {name}")
    return parse(data)


def metadata(root, cpv, package, archive):
    require(
        package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
        f"{cpv}: expected unedited ownership draft",
    )
    if os.path.lexists(root / "status"):
        require(
            check_capture.regular(root, "status").read_bytes().strip() == b"0",
            f"{cpv}: failed build",
        )
    inst = checked_json(root, "records/installed.json", package["installed_sha256"])
    flags = checked_json(root, "effective.json", package["effective_sha256"])
    require(
        inst["target"] == cpv and isinstance(inst["input_owners"], dict),
        f"{cpv}: wrong installed target or invalid ownership map",
    )
    require(flags.get("cpv", cpv) == cpv, f"{cpv}: wrong effective target")
    if "A" in flags:
        require(
            Path(archive["path"]).name in flags["A"].split(),
            f"{cpv}: effective A does not contain pinned archive",
        )
    inventory = review_owners.unique(
        (p["cpv"], review_owners.terms(p)) for p in inst["packages"]
    )
    effective = review_owners.terms(flags)
    # A compile-only capture usually has no installed copy of the target.
    # Don't let scan's effective override hide contrary VDB evidence.
    if cpv in inventory:
        old = inventory[cpv]
        require(
            old["license"] == effective["license"]
            and (old["restrict"] is None or old["restrict"] == effective["restrict"]),
            f"{cpv}: conflicting installed/effective LICENSE or RESTRICT",
        )
    inventory[cpv] = effective
    return inst, flags, inventory


def link(root, row, original, inst, inventory):
    cpv, name, digest = row["cpv"], row["record"], row["capture_sha256"]
    rec = checked_json(root, "records/links-bfd/" + name, digest)
    reason = check_capture.classify(rec, cpv)
    require(reason is None, f"{name}: {reason}")
    require(
        isinstance(rec["argv0"], str)
        and rec["argv0"]
        and isinstance(rec["args"], list)
        and isinstance(rec["inputs"], list)
        and isinstance(rec.get("response_files", []), list)
        and type(rec["output_size"]) is int,
        f"{name}: malformed raw link",
    )
    shipped = {
        e["output_build_id"]
        for e in inst.get("target_elf", [])
        if e.get("output_build_id")
    }
    # Recompute case_id, the path/digest map, resolution evidence and owner
    # suggestions from the same raw inputs as review_owners.py.
    fresh = review_owners.candidate(rec, cpv, inst["input_owners"], inventory, shipped)
    require(
        original == dict(fresh, record=name) and original["owners_reviewed"] is False,
        f"{name}: stale or edited candidate",
    )
    require(
        fresh["case_id"] == row["case_id"] == rec.get("case_id", row["case_id"])
        and fresh["output"] == row["output"],
        f"{name}: case ID or output mismatch",
    )
    mapping = fresh["input_owners"]
    require(rec.get("input_owners", mapping) == mapping, f"{name}: conflicting owners")
    sizes = {}
    for item in rec["inputs"] + rec.get("response_files", []):
        owner = mapping[item["path"]]
        require(
            owner
            and owner == item.get("owner", owner)
            and type(item["size"]) is int
            and sizes.setdefault(item["sha256"], item["size"]) == item["size"],
            f"{name}: unresolved or invalid input {item['path']!r}",
        )
    require(
        any(mapping[i["path"]] == cpv for i in rec["inputs"]),
        f"{name}: no target-owned input",
    )
    return fresh


def selected_links(root, package, selection, inst, inventory):
    cpv = inst["target"]
    # coverage() reads every *.json in this directory, including probes.
    links = root / "records/links-bfd"
    for path in links.glob("*.json"):
        check_capture.regular(links, path.name)

    # 'approved' is the notice reviewer's selection key. No role, review
    # decision or packer approval is constructed.
    selected = {}
    used = {cpv}
    hints = {}
    for digest, row in sorted(selection.items()):
        require(
            digest in package["candidates"]
            and row["record"] not in package["excluded"],
            f"{cpv}: no draft candidate for {row['record']} ({digest})",
        )
        case = link(root, row, package["candidates"][digest], inst, inventory)
        selected[digest] = {"input_owners": case["input_owners"]}
        used.update(case["input_owners"].values())
        for path, proof in case["evidence"].items():
            if "possible_generators" in proof:
                hints.setdefault(digest, {})[path] = proof["possible_generators"]
    return {"approved": selected}, used, hints


def check_owner(draft, cpv, owner, info):
    require(
        review_notices.CPV.fullmatch(owner)
        and (owner == cpv or owner not in draft["packages"]),
        f"{cpv}: invalid or cross-target owner {owner}",
    )
    entry = draft["owners"][owner]
    require(
        entry["license"] == info["license"]
        and info["license"]
        and entry["observations"][cpv] == info
        and entry["notices"] == []
        and all(
            entry[k] is False
            for k in ("redistributable", "restrictions_reviewed", "notices_reviewed")
        ),
        f"{cpv}: inconsistent owner evidence for {owner}",
    )
    require(
        info["restrict"] is None or isinstance(info["restrict"], str),
        f"{owner}: invalid RESTRICT",
    )
    require(not info["blocked"], f"{owner}: blocked RESTRICT {info['restrict']}")


def notice_owners(observations, targets, extracted):
    """Use installed terms for shared owners but leave all their notices open."""
    owners, base, shared, unknown = {}, [], {}, {}
    for owner, by_target in sorted(observations.items()):
        info = next(iter(by_target.values()))
        require(
            all(value == info for value in by_target.values()),
            f"{owner}: conflicting installed LICENSE or RESTRICT across targets",
        )
        terms = {"LICENSE": info["license"]}
        entry = {"license": info["license"], "redistributable": False}
        if info["restrict"] is None:
            unknown[owner] = sorted(by_target)
        else:
            terms["RESTRICT"] = entry["restrict"] = info["restrict"]
        if owner in targets:
            entry.update(extracted["owners"][owner])
        else:
            base.append({"cpv": owner, "flags": terms})
            shared[owner] = {
                "observations": by_target,
                "missing": ["upstream", "texts"],
            }
        owners[owner] = entry
    return owners, base, shared, unknown


def bind(captures, draft, rows, extracted, sources):
    packages, recipes = {}, []
    inventory, observations, targets = {}, {}, {}
    for cpv, selection in sorted(rows.items()):
        require(cpv in draft["packages"], f"{cpv}: absent from ownership draft")
        package = draft["packages"][cpv]
        root = captures / cpv.replace("/", "__")
        archive = extracted["archives"][cpv]
        inst, flags, inventory[cpv] = metadata(root, cpv, package, archive)
        recipes.append({"cpv": cpv, "effective": flags})
        notice = extracted["owners"][cpv]
        require(
            inventory[cpv][cpv]["license"] == notice["license"],
            f"{cpv}: effective LICENSE differs from extraction",
        )
        for ref in [
            *notice["texts"].values(),
            *notice["upstream"],
            *archive["build_exceptions"],
        ]:
            review_notices.checked(sources, ref["path"], ref["sha256"])

        packages[cpv], used, hints = selected_links(
            root, package, selection, inst, inventory[cpv]
        )
        for owner in sorted(used):
            info = inventory[cpv][owner]
            check_owner(draft, cpv, owner, info)
            observations.setdefault(owner, {})[cpv] = info

        targets[cpv] = {
            "installed_sha256": package["installed_sha256"],
            "effective_sha256": package["effective_sha256"],
            "records": selection,
            "possible_generators": hints,
            "archive": {k: archive[k] for k in ("path", "sha256", "size")},
            "unmatched_members": archive["gaps"],
            "build_exceptions": archive["build_exceptions"],
            "review": notice["exceptions"],
            "missing_A": "A" not in flags,
            "additional_archives": sorted(
                set(flags.get("A", "").split()) - {Path(archive["path"]).name}
            ),
        }

    # A mixed draft may include captures outside the supplied directory.
    # Never consume those to validate or supplement a partial selection.
    complete = rows.keys() == draft["packages"].keys()
    require(review_owners.SHA.fullmatch(draft["snapshot"]), "invalid draft snapshot")
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        expected = sha(json.dumps([original, inventory], sort_keys=True).encode())
        require(expected == draft["snapshot"], "stale draft snapshot")

    owners, base, shared, unknown = notice_owners(observations, targets, extracted)
    issues = []
    uses = review_notices.coverage(
        captures, packages, targets.keys(), shared.keys(), issues
    )
    require(not issues, f"notice coverage mismatch: {issues}")
    for owner, gap in (targets | shared).items():
        gap["inputs"] = uses[owner]
    return {
        "recipes.json": recipes,
        "base-recipes.json": base,
        "gaps.json": {
            "review_required": True,
            "snapshot_checked": complete,
            "unselected_targets": sorted(extracted["owners"].keys() - rows.keys()),
            "targets": targets,
            "shared_owners": shared,
            "unknown_restrict": unknown,
        },
        "evidence.json": {
            "review_required": True,
            "packages": packages,
            "owners": owners,
        },
    }


def run(args):
    extracted = parse(review_notices.checked(args.work, "evidence.json", EXTRACTION))
    candidates = args.candidates.read_bytes()
    rows = select(candidates, extracted["owners"])
    draft = args.draft.read_bytes()
    files = bind(
        args.captures.resolve(strict=True),
        parse(draft),
        rows,
        extracted,
        args.work / "sources",
    )
    files["gaps.json"].update(
        extraction_sha256=EXTRACTION,
        draft_sha256=sha(draft),
        candidates_sha256=sha(candidates),
        source_revision=extracted["source_revision"],
        public_revision=extracted["public_revision"],
        part=extracted["part"],
    )
    # Reject invalid JSON values before creating anything. Write the review
    # input last so a failed write of the gap report cannot look complete.
    outputs = {
        name: json.dumps(data, indent=2, sort_keys=True, allow_nan=False)
        for name, data in files.items()
    }
    args.out.mkdir(mode=0o700, parents=True)
    for name, data in outputs.items():
        with open(
            args.out / name,
            "x",
            encoding="utf-8",
            opener=lambda path, flags: os.open(path, flags, 0o600),
        ) as dest:
            dest.write(data + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name, help_text in (
        ("captures", "recaptured root"),
        ("draft", "unedited review_owners.py draft"),
        ("candidates", "selected rows in candidates.csv"),
        ("work", "pinned extract12.py output directory"),
        ("out", "new private directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, help=help_text)
    try:
        run(parser.parse_args())
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        AttributeError,
        csv.Error,
    ) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
