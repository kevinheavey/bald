"""Verify the captured Gentoo build and its actual final link without executing it."""
from collections import Counter
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

from elftools.elf.elffile import ELFFile

from recipe import DEBUG, QIMGV, SCANTAILOR, TARGETS, locked_plan
import check_capture as gate
from check_capture import regular, require
from producer_gate import check_producer

sys.path.insert(0, str(DEBUG.parent))
import replay


def metadata(plan, root):
    recipe = plan["recipe"]
    cpv = recipe["cpv"]
    locked_plan(plan)
    flags = gate.metadata(root, cpv, plan["flags"])
    effective = json.loads(regular(root, "effective.json").read_bytes())
    observed = regular(root, "archives").read_text().split()
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    require(observed == effective["A"].split() == [r["file"] for r in recipe["archives"]]
            == installed["target_distfiles"], "compile archive mismatch")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    require(set(effective["USE"].split()) == set(plan["use"].split()), "target USE mismatch")
    packages = {p["cpv"]: p for p in installed["packages"]}
    require(len(packages) == len(installed["packages"]) and cpv not in packages,
            "duplicate or preinstalled target")
    for name, dep in (plan["tools"] | plan["providers"]).items():
        actual = packages[name]
        require(all(actual[k] == dep[k] for k in ("BINPKGMD5", "SLOT", "BUILD_TIME"))
                and set(actual["USE"].split()) == set(dep["USE"].split()),
                f"wrong installed provider {name}")
    return dict(A=observed, USE=effective["USE"], **flags)


def select(records, cpv, binary):
    require(binary.startswith(f"/var/tmp/portage/{cpv}/work/") and os.path.normpath(binary) == binary
            and Path(binary).name == TARGETS[cpv], "wrong target path")
    matches, excluded = [], []
    for name, record in records:
        reason = gate.classify(record, cpv)
        if not reason and os.path.normpath(os.path.join(record["cwd"], record["output"])) != binary:
            reason = "other output"
        if reason:
            excluded.append(dict(record=name, output=record["output"], reason=reason, exit=record["exit"]))
        else:
            require(record["env"]["EBUILD_PHASE"] == "compile", "not a compile link")
            matches.append((name, record))
    require(len(matches) == 1, "expected one successful final GNU link")
    return *matches[0], excluded


# qimgv calls atexit(). The C library supplies this one unit from a
# nonshared archive, even though the executable links dynamically.
LIBC = "/usr/lib64/libc_nonshared.a"
LIBC_SHA256 = "c238b263af7146a7b99debbb442461e08a202d49a1698b7ac4047d10556de924"


def unit(cu):
    die = cu.get_top_DIE()
    abbrev = cu.get_abbrev_table().get_abbrev(die.abbrev_code)
    require(die.tag == "DW_TAG_compile_unit"
            and sum(k == "DW_AT_producer" for k, _ in abbrev.iter_attr_specs()) == 1,
            "missing or ambiguous producer")
    return {k: die.attributes["DW_AT_" + k].value.decode() for k in ("comp_dir", "name", "producer")}


def glibc_unit(root, link, scratch):
    installed = json.loads(regular(root, "records/installed.json").read_bytes())
    require(installed["input_owners"][LIBC] == "sys-libs/glibc-2.43-r7"
            and [i["sha256"] for i in link["inputs"] if i["path"] == LIBC] == [LIBC_SHA256],
            "wrong glibc archive")
    # inspect_inputs verified and unpacked the archive under its SHA-256.
    raw = subprocess.check_output(["ar", "p", scratch / LIBC_SHA256, "atexit.oS"])
    require(hashlib.sha256(raw).hexdigest()
            == "5523c1a80662cacb4fc254bcf53b0c3cd943b638799989a9f619ea222271a8e0",
            "wrong glibc atexit member")
    obj = ELFFile(BytesIO(raw))
    cu, = obj.get_dwarf_info(follow_links=False).iter_CUs()
    return unit(cu)


def final_units(path, cpv, external):
    # Inspect the actual linked compilation units, including members of
    # ScanTailor's static libraries. Do not follow external debug references.
    with path.open("rb") as stream:
        elf = ELFFile(stream)
        require(elf["e_machine"] == "EM_X86_64" and elf["e_type"] in ("ET_EXEC", "ET_DYN")
                and elf.elfclass == 64 and elf.little_endian, "wrong output ELF")
        info = elf.get_section_by_name(".debug_info")
        require(info and info["sh_size"], "no final .debug_info")
        counts = Counter()
        other = []
        for cu in elf.get_dwarf_info(follow_links=False).iter_CUs():
            row = unit(cu)
            if not os.path.normpath(row["comp_dir"]).startswith(f"/var/tmp/portage/{cpv}/work/"):
                other.append(row)
                continue
            check_producer(row["producer"])
            counts[row["producer"]] += 1
        require(other == external, "unmatched external compilation unit")
        require(counts, "missing final compilation units")
        return info["sh_size"], counts


def verify(plan, root):
    cpv = plan["recipe"]["cpv"]
    settings = metadata(plan, root)
    binary = regular(root, "final.path").read_text().strip()
    records = ((p.name, json.loads(regular(root, p.relative_to(root)).read_bytes()))
               for p in sorted((root / "records/links-bfd").glob("*.json")))
    name, link, excluded = select(records, cpv, binary)
    capture_sha256 = replay.sha256(regular(root, "records/links-bfd/" + name))
    elf = regular(root, "final.elf")
    require(elf.stat().st_size == link["output_size"] and replay.sha256(elf) == link["output_sha256"],
            "final ELF mismatch")
    objects = {}
    with tempfile.TemporaryDirectory() as tmp:
        args = SimpleNamespace(scratch=Path(tmp), store=root / "store")
        direct = gate.inspect_inputs(replay, args, link, {}, objects)
        external = [glibc_unit(root, link, args.scratch)] if cpv == QIMGV else []
    length, producers = final_units(elf, cpv, external)
    expected = Counter(p for entry in direct for p in objects[entry["sha256"]]["producers"])
    for value in expected:
        check_producer(value)
    # Only ScanTailor links target-built static archives as well as direct .o files.
    require(expected <= producers if cpv == SCANTAILOR else expected == producers,
            "direct and final producers disagree")
    return dict(cpv=cpv, record=name, capture_sha256=capture_sha256, excluded=excluded,
                output=binary, sha256=link["output_sha256"],
                effective=settings, debug_info_bytes=length, producers=producers, objects=objects,
                direct_objects=direct, external_units=external)


if __name__ == "__main__":
    root = Path(sys.argv[2]).resolve()
    result = verify(json.loads(Path(sys.argv[1]).read_bytes()), root)
    with (root / "qt-images.json").open("x") as out:
        json.dump(result, out, indent=2)
    print(result["cpv"], result["effective"]["A"], len(result["direct_objects"]), "direct objects,",
          result["producers"].total(), "target units,", len(result["external_units"]), "system units,",
          len(result["excluded"]), "other links,",
          result["sha256"])
