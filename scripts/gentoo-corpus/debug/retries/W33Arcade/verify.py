"""Gate one named Arcade link, its compile inputs and guest GNU ld replay."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import sys

from elftools.elf.elffile import ELFFile

from stage import PLANS, check, flags
from check_capture import LDFLAGS, case_id, regular, require
from producer_gate import check_producer, inspect, load_object
from relink import named_link
from review_owners import resolve
from validate import digest, file_hash, index, integer, parse

# The only external CU observed is atexit.c from the pinned glibc static input.
LIBC_NONSHARED = "c238b263af7146a7b99debbb442461e08a202d49a1698b7ac4047d10556de924"
ATEXIT_PRODUCER = "59ece737a50ae76ac188311d6c655917dce5cd8cf9cc38e0455d0f4ea5762037"

# Direct objects, objects in local archives, linked game CUs, linked glibc CUs.
EXPECTED = {
    "games-action/gltron-0.70-r3": (1, 93, 88, 0),
    "games-arcade/abe-1.1-r2": (15, 0, 15, 1),
    "games-arcade/methane-3.0.2": (157, 0, 157, 0),
    "games-puzzle/gnurobbo-0.68": (13, 0, 13, 1),
    "games-puzzle/numptyphysics-0.3.8": (27, 36, 62, 0),
}


def metadata(root, plan):
    cpv = plan["cpv"]
    require(regular(root, "status").read_text().strip() == "0", "compile failed")
    effective = parse(regular(root, "effective.json").read_bytes())
    archives = plan["recipe"]["archives"]
    expected = sorted(a["file"] for a in archives)
    observed = regular(root, "archives").read_text().splitlines()
    require(observed and sorted(effective["A"].split()) == expected
            and all(s.split() == effective["A"].split() for s in observed), "archive mismatch")
    hashes = regular(root, "distfiles.sha256").read_text().splitlines()
    require(sorted(hashes) == sorted(f'{a["sha256"]}  {a["file"]}' for a in archives),
            "distfile SHA-256 mismatch")
    for key, value in flags(cpv).items():
        require(effective[key].split() == value.split(), f"wrong {key}")
    require(effective["LDFLAGS"].split() == LDFLAGS.split(), "wrong LDFLAGS")
    require(set(effective["USE"].split()) == set(plan["use"].split()), "wrong USE")
    require(effective["CHOST"] == "x86_64-pc-linux-gnu", "wrong CHOST")
    installed = parse(regular(root, "records/installed.json").read_bytes())
    require(installed["target"] == cpv, "wrong target")
    require(sorted(installed["target_distfiles"]) == expected, "collected distfile mismatch")
    providers = index(installed["packages"])
    for name, dep in (plan["base"] | plan["objects"]).items():
        require(name in providers and providers[name]["BINPKGMD5"] == dep["md5"]
                and set(providers[name]["USE"].split()) == set(dep["use"].split()),
                f"wrong provider {name}")
    return effective, installed["input_owners"]


def debug_flags(producer):
    check_producer(producer)
    options = [w for w in producer.split() if re.fullmatch(r"-g(?:gdb)?[0-3]?", w)]
    require(options[-1] == "-g", f"wrong final debug option: {producer}")


def members(data):
    # Only regular GNU archives from the pinned builds. Never follow thin members.
    require(data.startswith(b"!<arch>\n"), "expected a regular archive")
    pos = 8
    while pos < len(data):
        header = data[pos:pos + 60]
        require(len(header) == 60 and header[58:] == b"`\n", "bad ar header")
        require(header[16:28].strip() in (b"", b"0"), "non-deterministic archive timestamp")
        size = int(header[48:58])
        pos += 60
        end = pos + size
        require(0 <= size and end <= len(data), "bad ar length")
        if header[:16].strip() not in (b"/", b"//", b"/SYM64/"):
            yield data[pos:end]
        if size % 2:
            require(data[end:end + 1] == b"\n", "bad ar padding")
        pos = end + size % 2


def inputs(root, record, plan, owners):
    # Require valid bytes for all link inputs. Verify the target's ET_RELs,
    # including those in local .a files that the direct-object gate skips.
    direct, archived = [], []
    providers = plan["base"] | plan["objects"]
    entries = record["inputs"] + record["response_files"]
    hashes = {i["sha256"] for i in record["inputs"] if i["path"].endswith(".a")}
    for item in entries:
        path = os.path.normpath(os.path.join(record["cwd"], item["path"]))
        sha = digest(item["sha256"])
        require(integer(item["size"]) and "error" not in item, f"invalid input {path}")
        blob = regular(root, f"store/{sha[:2]}/{sha}.zst")
        data = load_object(blob, sha, item["size"])
        owner, evidence = resolve(item, record["cwd"], plan["cpv"], owners, providers)
        require(owner, f"unresolved input {path}: {evidence}")
        if owner != plan["cpv"] or item in record["response_files"]:
            continue
        require(path.startswith(record["cwd"] + "/"), f"unexpected object path {path}")
        if path.endswith(".a"):
            for body in members(data):
                if body.startswith(b"!<arch>\n"):
                    # GLtron also nests its two Lua archives in libscripting.a.
                    require(hashlib.sha256(body).hexdigest() in hashes, "untracked nested archive")
                else:
                    archived.extend(object_producers(body, path))
        else:
            require(path.endswith(".o"), f"unexpected input {path}")
            direct.extend(object_producers(data, path))
    require(direct, "no direct objects")
    return direct, archived


def object_producers(data, path):
    try:
        info = inspect(data)
        require(info and len(info["producers"]) == 1, "expected one compilation unit")
        debug_flags(info["producers"][0])
        return info["producers"]
    except ValueError as exc:
        raise ValueError(f"{path}: {exc}") from exc


def linked(elf, cpv, record):
    target = []
    runtime = 0
    has_libc = any(i["path"] == "/usr/lib64/libc_nonshared.a" and i["sha256"] == LIBC_NONSHARED
                   for i in record["inputs"])
    with elf.open("rb") as stream:
        binary = ELFFile(stream)
        require(binary["e_machine"] == "EM_X86_64" and binary.elfclass == 64 and binary.little_endian
                and binary["e_type"] in ("ET_EXEC", "ET_DYN"), "unexpected output format")
        for unit in binary.get_dwarf_info(follow_links=False).iter_CUs():
            die = unit.get_top_DIE()
            require(die.tag == "DW_TAG_compile_unit", "unexpected linked DWARF unit")
            attrs = die.attributes
            producer = attrs["DW_AT_producer"].value.decode()
            directory = attrs["DW_AT_comp_dir"].value.decode()
            if directory.startswith(f"/var/tmp/portage/{cpv}/work/"):
                debug_flags(producer)
                target.append(producer)
            else:
                require(has_libc and attrs["DW_AT_name"].value == b"atexit.c"
                        and directory == "/var/tmp/portage/sys-libs/glibc-2.43-r7/work/glibc-2.43/stdlib"
                        and hashlib.sha256(producer.encode()).hexdigest() == ATEXIT_PRODUCER,
                        f"unexpected unit from {directory}")
                runtime += 1
    return target, runtime


def verify(plan_path, root):
    cpv = root.name.replace("__", "/", 1)
    require(cpv in PLANS, "unexpected CPV")
    check(plan_path, PLANS[cpv])
    plan = parse(plan_path.read_bytes())
    require(plan["cpv"] == cpv, "plan CPV mismatch")
    effective, owners = metadata(root, plan)
    files = sorted((root / "records/links-bfd").glob("*.json"))
    records = (parse(regular(root, f.relative_to(root)).read_bytes()) for f in files)
    record = named_link(records, cpv)
    elf = regular(root, "final.elf")
    replayed = regular(root, "replay.sha256").read_text().strip()
    require(file_hash(elf) == record["output_sha256"] == replayed
            and elf.stat().st_size == record["output_size"], "ELF/replay mismatch")
    direct, archived = inputs(root, record, plan, owners)
    target, system = linked(elf, cpv, record)
    counts = len(direct), len(archived), len(target), system
    require(counts == EXPECTED[cpv], f"unexpected object or CU counts {counts}")
    require(Counter(direct) <= Counter(target) <= Counter(direct + archived),
            "linked producers disagree with inputs")
    return dict(cpv=cpv, A=effective["A"], case_id=case_id(record), replay_sha256=replayed,
                flags={key: effective[key] for key in ("CFLAGS", "CXXFLAGS", "LDFLAGS")},
                direct=len(direct), archived=len(archived), linked=len(target), glibc=system)


if __name__ == "__main__":
    print(json.dumps(verify(Path(sys.argv[1]), Path(sys.argv[2]).resolve()), sort_keys=True))
