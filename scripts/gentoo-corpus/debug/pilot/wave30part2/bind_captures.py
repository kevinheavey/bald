# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "zstandard>=0.22"]
# ///
"""Bind wave 30 part 2 notice evidence to selected private GNU links offline."""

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
from pilot.wave32part01.bind_captures import HEADER, invocation, output_path, owner_terms
from review_owners import parse, require, sha

# Exact extract_wave30part2.py output pinned by test_wave30part2.py.
# Includes the CPVs, revisions, archives, member ranges and every notice hash.
EXTRACTION = "55efa577a17ba706d89d82c0f613df525208a6273415a21125f5c009e735c571"

# All thirteen configurations.parquet rows for these eleven targets. The
# extractor records archives but not USE. The public integration test checks both.
BASE_USE = "abi_x86_64 amd64 elibc_glibc kernel_linux"
EXTRA_USE = {
    "app-admin/sysstat-12.6.2-r2": ("nls",),
    "dev-libs/fuzzylite-6.0": ("", "test"),
    "net-dns/libidn-1.44": ("nls", "nls test"),
    "net-libs/pacparser-1.4.6": ("python_targets_python3_14",),
}


def configurations(cpv):
    return [sorted(BASE_USE.split() + extra.split()) for extra in EXTRA_USE.get(cpv, ("",))]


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
        require(
            re.fullmatch("[0-9a-f]{24}", cid) and review_owners.SHA.fullmatch(digest)
            and name.endswith(".json") and name == Path(name).name
            and name.isprintable() and "\\" not in name and "\0" not in output,
            f"{label}: invalid capture identity",
        )
        records = selected.setdefault(cpv, {})
        require(name not in records and cid not in ids and digest not in hashes,
                f"{label}: duplicate selection")
        ids.add(cid)
        hashes.add(digest)
        records[name] = (cid, digest, output)
    require(selected, "no wave30part2 candidates")
    return selected, outside


def checked(root, name, digest):
    raw = check_capture.regular(root, name).read_bytes()
    require(sha(raw) == digest, f"SHA-256 mismatch: {name}")
    return parse(raw)


def terms(row):
    if "RESTRICT" in row:
        require(isinstance(row["RESTRICT"], str) and "\0" not in row["RESTRICT"],
                "invalid RESTRICT")
    return review_owners.terms(row)


def metadata(root, cpv, package, source, warnings):
    require(package["cp"] == review_owners.cp(cpv) and package["approved"] == {},
            f"{cpv}: expected unedited ownership draft")
    installed = checked(root, "records/installed.json", package["installed_sha256"])
    flags = checked(root, "effective.json", package["effective_sha256"])
    require(installed["target"] == cpv, f"{cpv}: installed target mismatch")
    require(isinstance(installed["packages"], list)
            and isinstance(installed["input_owners"], dict)
            and isinstance(installed.get("target_elf", []), list),
            f"{cpv}: invalid installed inventory")
    category, pf = cpv.split("/")
    identity = {"cpv": cpv, "CPV": cpv, "target": cpv, "CATEGORY": category, "PF": pf}
    for key, expected in identity.items():
        require(flags.get(key, expected) == expected, f"{cpv}: effective {key} mismatch")
    inventory = review_owners.unique((p["cpv"], terms(p)) for p in installed["packages"])
    require(all(owner in inventory for owner in installed["input_owners"].values()),
            f"{cpv}: recorded owner missing from installed packages")
    current = terms(flags)
    require(current["license"] == source["owners"][cpv]["license"],
            f"{cpv}: effective LICENSE differs from pinned source")
    # A compile need not install the target. Check a previous VDB entry
    # before applying scan()'s override, without borrowing missing terms.
    if cpv in inventory:
        old = inventory[cpv]
        require(old["license"] == current["license"] and not old["blocked"]
                and (None in (old["restrict"], current["restrict"])
                     or old["restrict"] == current["restrict"]),
                f"{cpv}: conflicting installed and effective terms")
    inventory[cpv] = current

    archive = Path(source["archives"][cpv]["path"]).name
    if "target_distfiles" in installed:
        require(installed["target_distfiles"] in ([], [archive]),
                f"{cpv}: installed archive mismatch")
    if os.path.lexists(root / "status"):
        require(check_capture.regular(root, "status").read_bytes().strip() == b"0",
                f"{cpv}: failed build")
    else:
        warnings.append(f"{cpv}: no captured build status")
    if os.path.lexists(root / "archives"):
        lines = check_capture.regular(root, "archives").read_text().splitlines()
        require(lines and all(line.split() == [archive] for line in lines),
                f"{cpv}: conflicting compile archives")
    if "A" in flags:
        require(flags["A"].split() == [archive], f"{cpv}: effective A mismatch")
    if "USE" in flags:
        require(sorted(flags["USE"].split()) in configurations(cpv),
                f"{cpv}: effective USE mismatch")
    for key in ("A", "USE"):
        if key not in flags:
            warnings.append(f"{cpv}: no captured {key} to compare with source")
    effective = {k: flags[k] for k in ("LICENSE", "RESTRICT", "A", "USE") if k in flags}
    return installed, effective, inventory


def check_paths(raw, case, cpv, label, warnings):
    mapping = case["input_owners"]
    inputs = raw["inputs"] + raw.get("response_files", [])
    require(len(mapping) == len(inputs) and raw.get("input_owners", mapping) == mapping,
            f"{label}: duplicate path or conflicting owners")

    # Compare Linux paths lexically, without opening anything on the host.
    def location(path):
        return "/" + posixpath.normpath(posixpath.join(raw["cwd"], path)).lstrip("/")

    # Also catch probe aliases like CMakeFiles/./CMakeScratch/ and /dev/./null.
    output = location(raw["output"])
    require(raw.get("role") != "configure-probe"
            and not any(d in raw["cwd"] + "/" for d in check_capture.PROBE_DIRS)
            and check_capture.classify(dict(raw, output=output), cpv) is None,
            f"{label}: configure probe")
    paths, sizes = {}, {}
    for item in inputs:
        path, digest, size = item["path"], item["sha256"], item["size"]
        absolute = location(path)
        real = item.get("real", absolute)
        require(type(size) is int and sizes.setdefault(digest, size) == size
                and "\0" not in path and "\0" not in real and "error" not in item
                and location(real) == real,
                f"{label}: invalid input {path!r}")
        require(output not in (absolute, real) and paths.setdefault(real, digest) == digest,
                f"{label}: overlapping or inconsistent files at {path!r}")
        owner = mapping[path]
        require(owner and item.get("owner", owner) == owner,
                f"{label}: unresolved or conflicting owner for {path!r}")
        if "possible_generators" in case["evidence"][path]:
            warnings.append(f"{label}: verify generator {owner} for {path!r}")
    require(any(mapping[item["path"]] == cpv for item in raw["inputs"]),
            f"{label}: no target-owned input")


def links(root, cpv, records, package, installed, inventory, warnings):
    directory = root / "records/links-bfd"
    # The notice reviewer hashes even unselected siblings looking for duplicates.
    require(directory.resolve(strict=True) == directory and directory.is_dir(),
            f"{cpv}: unsafe links directory")
    for path in directory.glob("*.json"):
        check_capture.regular(directory, path.name)
    shipped = {e["output_build_id"] for e in installed.get("target_elf", [])
               if e.get("output_build_id")}
    selected = {}
    for name, (cid, digest, output) in sorted(records.items()):
        label = f"{cpv} {name}"
        raw = checked(directory, name, digest)
        # Share the reference binder's GNU link, CPV, probe and argv checks.
        invocation(raw, cpv, label)
        responses = [item["path"] for item in raw.get("response_files", [])]
        if responses:
            args = raw["args"]
            require(responses == [a[1:] for a in args if a.startswith("@") and len(a) > 1],
                    f"{label}: response file order mismatch")
            # Never expand untrusted @paths on the host. An empty sentinel
            # distinguishes an absent -o from the shim's default of a.out.
            direct = output_path(["-o", "", *args])
            require(not direct or direct == output, f"{label}: output argument mismatch")
            warnings.append(f"{label}: verify response file expansion separately")

        case = review_owners.candidate(raw, cpv, installed["input_owners"], inventory, shipped)
        case["record"] = name
        require(case["case_id"] == cid == raw.get("case_id", cid)
                and case["output"] == output and raw.get("cp", package["cp"]) == package["cp"],
                f"{label}: link identity mismatch")
        original = package["candidates"].get(digest)
        require(name not in package["excluded"] and original == case
                and original["owners_reviewed"] is False,
                f"{label}: stale or edited ownership candidate")
        check_paths(raw, case, cpv, label, warnings)
        # 'approved' is only review_notices.coverage's selector. Drop all roles.
        selected[digest] = {
            key: case[key] for key in ("record", "case_id", "output", "inputs",
                                       "input_owners", "evidence")
        }
        selected[digest].update(output_sha256=raw["output_sha256"], response_files=responses)
    return selected


def bind(captures, draft, selected, source):
    packages, owners, inventories = {}, {}, {}
    recipes, base, warnings = [], {}, []
    for cpv, records in sorted(selected.items()):
        root = captures / cpv.replace("/", "__")
        require(cpv in draft["packages"], f"{cpv}: missing from ownership draft")
        package = draft["packages"][cpv]
        installed, flags, inventory = metadata(root, cpv, package, source, warnings)
        inventories[cpv] = inventory
        recipes.append(dict(cpv=cpv, effective=flags))
        cases = links(root, cpv, records, package, installed, inventory, warnings)
        packages[cpv] = dict(approved=cases, installed_sha256=package["installed_sha256"],
                             effective_sha256=package["effective_sha256"])
        used = {owner for case in cases.values() for owner in case["input_owners"].values()}
        for owner in sorted(used):
            require(review_notices.CPV.fullmatch(owner)
                    and (owner == cpv or owner not in draft["packages"]),
                    f"{cpv}: invalid or cross-target owner {owner}")
            require("missing_restrict" not in draft["owners"][owner],
                    f"{owner}: expected an unedited owner")
            info = owner_terms(draft, cpv, owner, inventory[owner])
            if owner == cpv:
                owners[cpv] = {**source["owners"][cpv], **info}
            else:
                require(owners.setdefault(owner, info) == info,
                        f"{owner}: conflicting installed terms")
                base[owner] = {k.upper(): info[k] for k in ("license", "restrict") if k in info}

    # review_owners hashes every installed inventory, including other parts.
    snapshot = draft["snapshot"]
    require(review_owners.SHA.fullmatch(snapshot), "invalid ownership snapshot")
    complete = selected.keys() == draft["packages"].keys()
    if complete:
        original = {k: v for k, v in draft.items() if k != "snapshot"}
        require(sha(json.dumps([original, inventories], sort_keys=True).encode()) == snapshot,
                "stale ownership snapshot")
    else:
        warnings.append("Subset of ownership draft. Global snapshot checksum not recomputed.")

    evidence = {k: source[k] for k in ("source_revision", "public_revision", "part")}
    evidence.update(
        review_required=True, snapshot=snapshot, snapshot_checked=complete,
        extractor_sha256={"evidence.json": EXTRACTION}, packages=packages, owners=owners,
        archives={cpv: source["archives"][cpv] for cpv in packages},
    )
    return evidence, recipes, [dict(cpv=c, flags=base[c]) for c in sorted(base)], warnings


def stage(args):
    require(not os.path.lexists(args.out), "output must be new")
    work = args.work.resolve(strict=True)
    captures = args.captures.resolve(strict=True)
    require(not any(args.out.resolve().is_relative_to(p) for p in (work, captures)),
            "output inside inputs")
    source = checked(work, "evidence.json", EXTRACTION)
    for path in (args.candidates, args.draft):
        require(path.is_file() and not path.is_symlink(), f"expected regular file: {path.name}")
    csv_data, draft_data = args.candidates.read_bytes(), args.draft.read_bytes()
    selected, outside = selection(csv_data, source["owners"])
    evidence, recipes, base, warnings = bind(captures, parse(draft_data), selected, source)
    evidence.update(candidates_sha256=sha(csv_data), draft_sha256=sha(draft_data))
    shared = [row["cpv"] for row in base]
    unknown = sorted(cpv for cpv, info in evidence["owners"].items() if "restrict" not in info)
    for cpv in selected:
        info = evidence["owners"][cpv]
        for item in [*info["upstream"], *info["texts"].values()]:
            check_capture.regular(work / "sources", item["path"])

    # Keep all files private, and expose the new directory only after the
    # notice reviewer has rehashed the selected sources and capture records.
    with tempfile.TemporaryDirectory(dir=args.out.parent) as tmp:
        private = Path(tmp) / "private"
        private.mkdir(mode=0o700)

        def save(name, value):
            path = private / name
            path.write_text(json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n",
                            encoding="utf-8")
            return path

        result = review_notices.review(argparse.Namespace(
            captures=captures, sources=work / "sources", public_part=None,
            recipes=save("recipes.json", recipes), base_recipes=save("base-recipes.json", base),
            evidence=save("evidence.json", evidence), out=private / "notice-stage",
        ))
        missing = {f"{cpv}: unknown RESTRICT" for cpv in unknown}
        for issue in result["issues"]:
            require(issue.partition(":")[0] in shared or issue in missing, issue)
        require(result["review_required"] is True and missing.issubset(result["issues"])
                and set(result["uncovered"]) == set(shared) | set(unknown)
                and all(o["redistributable"] is False for o in result["owners"].values()),
                "unexpected notice review result")
        result["warnings"].extend(warnings)
        result.update(shared_owners=shared, unknown_restrict=unknown,
                      snapshot_checked=evidence["snapshot_checked"], outside_part_rows=outside,
                      unselected_targets=sorted(source["owners"].keys() - selected.keys()))
        save("gaps.json", result)
        require(not os.path.lexists(args.out), "output must be new")
        private.rename(args.out)
    return int(bool(result["issues"]))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name, label, help_text in (
        ("captures", "DIR", "private recaptured directory"),
        ("draft", "FILE", "original review_owners.py JSON"),
        ("candidates", "FILE", "CSV with header " + ",".join(HEADER)),
        ("work", "DIR", "pinned extract_wave30part2.py output"),
        ("out", "NEWDIR", "new private review directory"),
    ):
        parser.add_argument("--" + name, type=Path, required=True, metavar=label, help=help_text)
    args = parser.parse_args(argv)
    try:
        status = stage(args)
    except (OSError, ValueError, KeyError, TypeError, AttributeError,
            RuntimeError, csv.Error) as exc:
        parser.error(str(exc))
    if status:
        print("Private notice draft has outstanding issues. See gaps.json.", file=sys.stderr)
    return status


if __name__ == "__main__":
    os.umask(0o077)
    raise SystemExit(main())
