#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow>=17", "pyelftools>=0.32", "zstandard>=0.22"]
# ///
"""Pre-screen captured direct objects before replay. See producer-gate.md."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re

from elftools.elf.elffile import ELFFile

import check_capture
import validate
from validate import require

SUFFIXES = (".lo", ".o", ".os", ".obj")


def check_producer(value):
    require(value and value.isprintable() and ": " not in value,
            "missing or ambiguous DW_AT_producer")
    flags = value.split()
    require(not flags[0].startswith("-") and "DW_AT_producer" not in value,
            "ambiguous producer identity")
    opts = [flag for flag in flags if flag.startswith("-O")]
    require(opts, "no explicit optimization level")
    require(opts[-1] == "-O0", f"final optimization {opts[-1]}")
    debug = [flag for flag in flags if re.fullmatch(r"-g(?:gdb)?[0-3]?", flag)]
    require("-g" in flags and debug[-1] not in ("-g0", "-ggdb0"), "missing or disabled -g")


def inspect(data):
    if not data.startswith(b"\x7fELF"):
        return None
    elf = ELFFile(io.BytesIO(data))
    if elf["e_type"] != "ET_REL":
        return None
    require(data[:6] == b"\x7fELF\x02\x01" and elf["e_machine"] == "EM_X86_64",
            "expected little-endian x86-64 object")
    sections = [s for s in elf.iter_sections() if s.name == ".debug_info"]
    require(len(sections) == 1 and sections[0]["sh_type"] == "SHT_PROGBITS"
            and sections[0]["sh_size"], "missing or ambiguous .debug_info")
    producers = []
    for cu in elf.get_dwarf_info(follow_links=False).iter_CUs():
        die = cu.get_top_DIE()
        # A DIE's attribute dictionary alone hides repeated attributes.
        abbrev = cu.get_abbrev_table().get_abbrev(die.abbrev_code)
        require(die.tag == "DW_TAG_compile_unit"
                and sum(name == "DW_AT_producer" for name, _ in abbrev.iter_attr_specs()) == 1,
                "missing or ambiguous CU producer")
        producer = die.attributes["DW_AT_producer"].value.decode()
        check_producer(producer)
        producers.append(producer)
    require(producers, "no DWARF compilation units")
    return {"debug_info_bytes": sections[0]["sh_size"], "producers": producers}


def load_object(path, digest, size):
    data = validate.decode_member(path.read_bytes(), size)
    require(len(data) == size and hashlib.sha256(data).hexdigest() == digest,
            "object size or SHA-256 mismatch")
    return data


def candidate(record):
    output = record["output"]
    env = record.get("env")
    phase = env.get("EBUILD_PHASE") if isinstance(env, dict) else record.get("ebuild_phase")
    return (record["exit"] == 0 and record["output_kind"] in ("dyn", "exec")
            and output != "/dev/null" and not check_capture.PROBE.fullmatch(os.path.basename(output))
            and not any(d in os.path.join(record["cwd"], output) for d in check_capture.PROBE_DIRS)
            and phase != "configure")


def screen(record, cpv, store, cache, objects, owners=None):
    direct = []
    errors = []
    for item in record["inputs"]:
        path = item["path"]
        if owners is not None:
            require(validate.string(owners[path]), "missing owner")
            if owners[path] != cpv:
                continue
        elif "owner" in item:
            if item["owner"] != cpv:
                continue
        else:
            name = os.path.normpath(os.path.join(record["cwd"], path))
            if name.startswith(("/usr/", "/lib/", "/lib64/")):
                continue
        if item.get("response_file") and owners is None:
            continue
        digest = validate.digest(item["sha256"])
        size = item["size"]
        require(validate.integer(size, 0) and not item.get("error"), "invalid input metadata")
        key = store, digest
        if key not in cache:
            try:
                data = load_object(store / digest[:2] / (digest + ".zst"), digest, size)
                if digest not in objects:
                    objects[digest] = inspect(data)
                del data
                cache[key] = size, None
            except Exception as exc:
                # Binary parsers raise several exception types. Fail this input
                # and retain the failure for other links using the same blob.
                cache[key] = size, f"{type(exc).__name__}: {exc}"
        length, error = cache[key]
        if length != size:
            error = "inconsistent input size"
        elif not error and (objects[digest] is not None) != path.endswith(SUFFIXES):
            error = "ELF type and object suffix disagree"
        if error:
            errors.append({"path": path, "sha256": digest, "error": error})
        elif objects[digest] is not None:
            direct.append({"path": path, "sha256": digest})
    if not direct and not errors:
        errors.append({"error": "no direct debug object"})
    return {"direct_objects": direct, "errors": errors}


def run(captures, store=None, approval=None):
    cache, objects, cases = {}, {}, {}
    if approval is None:
        roots = [captures] if (captures / "records").is_dir() else sorted(captures.glob("*__*"))
        packages = [(root.name.replace("__", "/", 1), root, None) for root in roots]
    else:
        packages = [(cpv, captures / cpv.replace("/", "__"), package["approved"])
                    for cpv, package in approval["packages"].items()]
    require(packages, "no capture directories")
    for cpv, root, approved in packages:
        pending = set(approved or {})
        require(approved is None or pending, "empty approval subset")
        before = len(cases)
        for file in sorted((root / "records/links-bfd").glob("*.json")):
            raw = file.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            if approved is not None and digest not in approved:
                continue
            pending.discard(digest)
            try:
                record = validate.parse(raw)
                if approved is None and not candidate(record):
                    continue
                owners = None
                if approved is not None:
                    owners = approved[digest]["input_owners"]
                    require(isinstance(owners, dict), "invalid input owners")
                target = record.get("cpv", cpv) if approved is None else cpv
                result = screen(record, target, store or root / "store", cache, objects, owners)
            except (KeyError, ValueError, TypeError, AttributeError) as exc:
                result = {"errors": [{"error": f"invalid record: {exc}"}]}
            cases[str(file.relative_to(captures))] = dict(result, capture_sha256=digest)
        require(not pending, f"{cpv}: missing approved captures {sorted(pending)}")
        require(len(cases) > before, f"{cpv}: no candidate links")
    return {"passed": all(not case["errors"] for case in cases.values()), "cases": cases,
            "objects": {key: value for key, value in objects.items() if value is not None}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--captures", type=Path, required=True)
    parser.add_argument("--store", type=Path, help="shared capture store")
    parser.add_argument("--approval", type=Path, help="pack.py approval subset and owners")
    args = parser.parse_args()
    try:
        approval = validate.parse(args.approval.read_bytes()) if args.approval else None
        report = run(args.captures, args.store, approval)
    except (OSError, KeyError, TypeError, ValueError, AttributeError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, sort_keys=True, indent=2))
    return int(not report["passed"])


if __name__ == "__main__":
    raise SystemExit(main())
