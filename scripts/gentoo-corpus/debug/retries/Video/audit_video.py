"""Verify copied final-link inputs offline, without invoking a linker."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from check_video import FINAL, LOCK, final_link, validate_metadata


def audit(root):
    cpv = root.name.replace("__", "/")
    binary = Path("/var/tmp/portage", cpv, "work", FINAL[cpv])
    final = json.loads((root / "final.json").read_text())
    installed = json.loads((root / "records/installed.json").read_text())
    validate_metadata(cpv, json.loads((root / "effective.json").read_text()),
                      (root / "archives").read_text(), {p["cpv"]: p for p in installed["packages"]})
    records = {p.name: json.loads(p.read_text()) for p in (root / "records/links-bfd").glob("*.json")}
    link = final_link(records, binary, final["sha256"])
    if link != final["link"] or cpv != final["cpv"] or (root / "status").read_text().strip() != "0":
        raise ValueError(f"{cpv}: inconsistent final link")
    record = records[link]
    owners = set()
    digests = set()
    for item in record["inputs"] + record["response_files"]:
        owners.add(installed["input_owners"].get(item["path"]))
        digest = item["sha256"]
        if not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError("invalid input hash")
        blob = root / "store" / digest[:2] / (digest + ".zst")
        with subprocess.Popen(["zstd", "-dc", blob], stdout=subprocess.PIPE) as proc:
            actual = hashlib.file_digest(proc.stdout, "sha256").hexdigest()
        if proc.returncode or actual != digest:
            raise ValueError(f"{cpv}: corrupt input {item['path']}")
        digests.add(digest)
    missing = set(LOCK["packages"][cpv]["dependencies"]) - owners
    if missing or not digests:
        raise ValueError(f"{cpv}: missing link inputs or owners {missing}")
    print(cpv, len(digests), "distinct final inputs verified,", len(records) - 1, "other links excluded")


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        audit(Path(arg))
