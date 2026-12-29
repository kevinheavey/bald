"""Check compile evidence and inspect the linked ELF inside the guest."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

LOCK = json.loads(Path(__file__).with_name("inputs.json").read_text())
FINAL = {
    "media-video/cpvts-1.2-r1": "cpvts/cpvts",
    "media-video/dvbsnoop-1.4.50-r3": "dvbsnoop-1.4.50/src/dvbsnoop",
    "media-video/lsdvd-0.17": "lsdvd-0.17/lsdvd",
}


def final_link(records, binary, digest):
    matches = [name for name, rec in records.items()
               if rec["exit"] == 0 and rec["env"].get("EBUILD_PHASE") == "compile"
               and Path(rec["cwd"], rec["output"]) == binary
               and rec.get("output_sha256") == digest]
    if len(matches) != 1:
        raise ValueError(f"expected one successful compile link for {binary}, got {matches}")
    return matches[0]


def producers(info):
    rows = [line.split("DW_AT_producer", 1)[1].strip()
            for line in info.splitlines() if "DW_AT_producer" in line]
    if not rows or len(rows) != info.count("DW_TAG_compile_unit"):
        raise ValueError("missing compilation unit producer")
    for row in rows:
        options = re.findall(r"(?<!\S)-(?:O\w*|g\d*)(?!\S)", row)
        if sorted(options) != ["-O0", "-g"]:
            raise ValueError(f"unexpected producer flags in {row}")
    return rows


def validate_metadata(cpv, effective, archives, installed):
    recipe = LOCK["packages"][cpv]
    if archives.strip() != recipe["file"] or effective["A"] != recipe["file"]:
        raise ValueError("wrong compile archive list")
    for key in ("CFLAGS", "CXXFLAGS"):
        flags = "-O0 -g -pipe"
        if key == "CFLAGS" and cpv == "media-video/dvbsnoop-1.4.50-r3":
            flags += " -std=gnu17"
        if effective[key] != flags:
            raise ValueError(f"unexpected {key}: {effective[key]}")
    if set(effective["USE"].split()) != set("abi_x86_64 amd64 elibc_glibc kernel_linux".split()):
        raise ValueError("unexpected USE")
    required = dict(LOCK["base"])
    for dep in recipe["dependencies"]:
        required[dep] = LOCK["objects"][dep]["md5"]
    for name, md5 in required.items():
        if installed[name]["BINPKGMD5"] != md5:
            raise ValueError(f"wrong binary for {name}")


def main(cpv):
    root = Path("/corpus")
    if (root / "status").read_text().strip() != "0":
        raise ValueError("build failed")
    installed = json.loads((root / "records/installed.json").read_text())
    validate_metadata(cpv, json.loads((root / "effective.json").read_text()),
                      (root / "archives").read_text(), {p["cpv"]: p for p in installed["packages"]})
    binary = Path("/var/tmp/portage", cpv, "work", FINAL[cpv])
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    records = {p.name: json.loads(p.read_text()) for p in (root / "records/links-bfd").glob("*.json")}
    link = final_link(records, binary, digest)
    info = subprocess.check_output(["readelf", "--debug-dump=info", "--wide", binary], text=True)
    rows = producers(info)
    evidence = dict(cpv=cpv, link=link, sha256=digest, units=len(rows), producers=sorted(set(rows)))
    (root / "final.json").write_text(json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    main(sys.argv[1])
