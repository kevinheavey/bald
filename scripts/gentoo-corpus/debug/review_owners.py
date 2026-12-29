# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17"]
# ///
"""Draft private debug ownership evidence. See review-owners.md."""

import argparse
import hashlib
import importlib.util
import json
import os
import posixpath
import re
from pathlib import Path

import pyarrow.parquet as pq

spec = importlib.util.spec_from_file_location(
    "dataset", Path(__file__).resolve().parents[1] / "build-dataset.py"
)
dataset = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dataset)
SHA = re.compile("[0-9a-f]{64}")
CPV = re.compile(r"([\w+-]+/[\w+.-]+)-[0-9][\w.]*?(?:-r[0-9]+)?")
ROLES = ("shipped", "build-internal", "test")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cp(cpv):
    match = CPV.fullmatch(cpv)
    require(match, f"invalid CPV {cpv}")
    return match[1]


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate key {key}")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=unique)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def release_matches(index, wanted):
    matches = set()
    for batch in pq.ParquetFile(index).iter_batches(columns=["sha256"]):
        for digest in batch.column(0).to_pylist():
            if not isinstance(digest, str) or not SHA.fullmatch(digest):
                raise ValueError("invalid release sha256")
            if digest in wanted:
                matches.add(digest)
    return sorted(matches)


def resolve(item, cwd, target, installed, packages):
    # Paths belong to the capture namespace. Never resolve against this host.
    path = item["path"]
    absolute = posixpath.join(cwd, path)
    real = posixpath.join(cwd, item.get("real") or path)
    names = {
        path,
        absolute,
        real,
        posixpath.normpath(absolute),
        posixpath.normpath(real),
    }
    evidence = {name: installed[name] for name in sorted(names) if name in installed}
    choices = set(evidence.values())
    local = f"/var/tmp/portage/{target}/"
    if all(posixpath.normpath(p).startswith(local) for p in (absolute, real)):
        choices.add(target)
        evidence["build_root"] = target
    if not choices:
        # Generated files can lack a VDB CONTENTS entry. Show hints separately.
        generator = None
        if path == "/etc/ld.so.conf":
            generator = "sys-apps/portage"
        elif re.fullmatch(r"/etc/ld\.so\.conf\.d/05gcc-[\w.-]+\.conf", path):
            generator = "sys-devel/gcc-config"
        if generator:
            generators = sorted(p for p in packages if cp(p) == generator)
            evidence["possible_generators"] = generators
            choices.update(generators)
    owner = next(iter(choices)) if len(choices) == 1 else None
    if not owner:
        evidence["issue"] = "conflict" if choices else "unresolved"
    elif owner != target and owner not in packages:
        evidence["issue"] = "absent from installed packages"
        owner = None
    return owner, evidence


def terms(info):
    value = info.get("RESTRICT")
    blocked = dataset.restrict_tokens(value or "") & (
        dataset.WITHHOLD_RESTRICT | {"fetch"}
    )
    return {
        "license": info.get("LICENSE", "").strip(),
        "restrict": value,
        "blocked": sorted(blocked),
    }


def candidate(rec, target, installed, packages, shipped):
    cwd = rec["cwd"]
    require(cwd.startswith("/"), "relative capture cwd")
    require(dataset.link_role(rec, set()) != "configure-probe", "configure probe")
    require(
        rec["flavor"] == "bfd"
        and rec["depfile"] is True
        and rec["exit"] == 0
        and rec["output_kind"] in ("dyn", "exec")
        and rec["output"] != "/dev/null"
        and rec["output_size"] > 0
        and SHA.fullmatch(rec["output_sha256"]),
        "incomplete GNU link",
    )
    owners, evidence, inputs = {}, {}, {}
    for item in rec["inputs"] + rec.get("response_files", []):
        path = item["path"]
        require(
            isinstance(path, str)
            and path
            and not item.get("error")
            and SHA.fullmatch(item.get("sha256", ""))
            and item["size"] >= 0,
            f"incomplete input {path}",
        )
        owner, proof = resolve(item, cwd, target, installed, packages)
        if path in inputs:
            require(
                (inputs[path], owners[path], evidence[path])
                == (item["sha256"], owner, proof),
                f"inconsistent repeated path {path}",
            )
        owners[path], evidence[path], inputs[path] = owner, proof, item["sha256"]
    require(rec["inputs"], "missing inputs")
    return {
        "case_id": dataset.case_id(rec),
        "output": rec["output"],
        "cwd": cwd,
        "suggested_role": dataset.link_role(rec, shipped),
        "role": None,
        "owners_reviewed": False,
        "input_owners": owners,
        "evidence": evidence,
        "inputs": inputs,
    }


def scan(root, targets):
    packages, inventory, owners = {}, {}, {}
    for target in sorted(targets):
        directory = root / target.replace("/", "__")
        records = directory / "records"
        installed_data = (records / "installed.json").read_bytes()
        inst = parse(installed_data)
        require(inst["target"] == target, f"installed target differs for {target}")
        base = unique((p["cpv"], terms(p)) for p in inst["packages"])
        effective = (directory / "effective.json").read_bytes()
        base[target] = terms(parse(effective))
        inventory[target] = base
        shipped = {
            e["output_build_id"]
            for e in inst.get("target_elf", [])
            if e.get("output_build_id")
        }
        cases, excluded = {}, {}
        packages[target] = {
            "cp": cp(target),
            "installed_sha256": sha(installed_data),
            "effective_sha256": sha(effective),
            "approved": {},
            "candidates": cases,
            "excluded": excluded,
        }
        paths = sorted((records / "links-bfd").glob("*.json"))
        require(paths, f"no captures for {target}")
        used = {target}
        for path in paths:
            raw = path.read_bytes()
            digest = sha(raw)
            require(digest not in cases, f"duplicate capture {digest}")
            try:
                rec = parse(raw)
                case = candidate(rec, target, inst["input_owners"], base, shipped)
            except (ValueError, TypeError, KeyError, AttributeError) as error:
                excluded[path.name] = {"capture_sha256": digest, "reason": str(error)}
                continue
            cases[digest] = dict(case, record=path.name)
            used.update(o for o in case["input_owners"].values() if o)
        for owner in sorted(used):
            entry = owners.setdefault(
                owner,
                {
                    "license": base[owner]["license"],
                    "notices": [],
                    "redistributable": False,
                    "restrictions_reviewed": False,
                    "notices_reviewed": False,
                    "observations": {},
                },
            )
            entry["observations"][target] = base[owner]
    return {"packages": packages, "owners": owners}, inventory


def reviewed(draft, inventory, decisions):
    """Extract only explicitly attested rows, checking against fresh evidence."""
    packages, owners, wanted, ids = {}, {}, set(), set()
    require(decisions["snapshot"] == draft["snapshot"], "stale review")
    for target, package in draft["packages"].items():
        approved = {}
        packages[target] = {"cp": package["cp"], "approved": approved}
        choices = decisions["packages"][target]["candidates"]
        for digest, choice in choices.items():
            if choice["role"] is None:
                continue
            case = package["candidates"][digest]
            cid = case["case_id"]
            require(
                choice["case_id"] == cid and cid not in ids,
                f"invalid or duplicate case {cid}",
            )
            ids.add(cid)
            mapping = choice["input_owners"]
            require(
                choice["role"] in ROLES
                and choice["owners_reviewed"] is True
                and mapping.keys() == case["inputs"].keys(),
                f"review role and owners {cid}",
            )
            for owner in {target, *mapping.values()}:
                require(
                    owner in inventory[target]
                    and (owner == target or owner not in inventory),
                    f"unknown or cross-target owner {owner}",
                )
                info = inventory[target][owner]
                decision = decisions["owners"][owner]
                restriction = info["restrict"]
                if restriction is None:
                    restriction = decision.get("missing_restrict", {}).get(target)
                require(
                    isinstance(restriction, str)
                    and not terms({"RESTRICT": restriction})["blocked"]
                    and decision["restrictions_reviewed"] is True
                    and decision["redistributable"] is True
                    and decision["license"]
                    and decision["license"] == info["license"],
                    f"check terms for {owner}",
                )
                notices = decision["notices"]
                require(
                    decision["notices_reviewed"] is True
                    and isinstance(notices, list)
                    and notices
                    and all(
                        re.fullmatch(r"notices/[^/]+", n)
                        and Path(n).name not in ("", "..", "notices")
                        for n in notices
                    ),
                    f"check notices for {owner}",
                )
                owners[owner] = {
                    "license": info["license"],
                    "redistributable": True,
                    "notices": notices,
                }
            approved[digest] = {
                "case_id": cid,
                "role": choice["role"],
                "input_owners": mapping,
            }
            wanted.update(case["inputs"].values())
        require(approved, f"no reviewed cases for {target}")
    return {
        "packages": packages,
        "owners": owners,
        "release_matches": sorted(wanted.intersection(draft["release_matches"])),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--captures", type=Path, required=True)
    parser.add_argument(
        "--cpv", action="append", required=True, help="exact target, repeatable"
    )
    parser.add_argument("--release-objects", required=True, type=Path)
    parser.add_argument(
        "--review", type=Path, help="human-edited draft for reviewed subset"
    )
    parser.add_argument("--out", type=Path, required=True, help="new private JSON file")
    args = parser.parse_args()
    try:
        targets = set(args.cpv)
        require(len(targets) == len(args.cpv), "repeated CPV")
        for target in targets:
            cp(target)
        draft, inventory = scan(args.captures, targets)
        digests = {
            d
            for p in draft["packages"].values()
            for c in p["candidates"].values()
            for d in c["inputs"].values()
        }
        draft["release_matches"] = release_matches(args.release_objects, digests)
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        result = (
            reviewed(draft, inventory, parse(args.review.read_bytes()))
            if args.review
            else draft
        )
        with open(
            args.out,
            "x",
            encoding="utf-8",
            opener=lambda path, flags: os.open(path, flags, 0o600),
        ) as out:
            json.dump(result, out, sort_keys=True, indent=2)
            out.write("\n")
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
