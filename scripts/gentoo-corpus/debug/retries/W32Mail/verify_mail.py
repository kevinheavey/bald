"""Check the pilot evidence and compiler settings on actual target inputs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from mail_retry import LOCK


def settings(cpv, effective, archive):
    recipe = LOCK["packages"][cpv]
    if archive != recipe["archive"]["file"] or effective["A"] != archive:
        raise ValueError(f"{cpv}: unexpected A")
    for key in ("CFLAGS", "CXXFLAGS"):
        if effective[key] != recipe["flags"]:
            raise ValueError(f"{cpv}: unexpected {key}")
    if set(effective["USE"].split()) != set(recipe["release_use"].split()):
        raise ValueError(f"{cpv}: unexpected USE")


def producers(text):
    rows = [line.split() for line in text.splitlines() if "DW_AT_producer" in line]
    if not rows:
        raise ValueError("missing DWARF producer")
    for row in rows:
        opt = [s for s in row if s.startswith("-O")]
        debug = [s for s in row if re.fullmatch(r"-g[0-3]?", s)]
        if opt[-1:] != ["-O0"] or debug[-1:] != ["-g"]:
            raise ValueError(f"wrong final flags: {row}")
    return len(rows)


def verify(cpv, root):
    recipe = LOCK["packages"][cpv]
    if (root / "status").read_text().strip() != "0":
        raise ValueError(f"{cpv}: compile failed")
    archive = (root / "archives").read_text().strip()
    settings(cpv, json.loads((root / "effective.json").read_text()), archive)
    objects = {}
    for path in (root / "records/links-bfd").glob("*.json"):
        link = json.loads(path.read_text())
        if link["exit"] or not link.get("output_sha256"):
            continue
        if Path(link["output"]).name != recipe["output"]:
            continue
        for item in link["inputs"]:
            name = Path(item["path"])
            if not name.is_absolute() and name.suffix in (".o", ".a"):
                objects[item["sha256"]] = name
    if not objects:
        raise ValueError(f"{cpv}: no target inputs")
    installed = json.loads((root / "records/installed.json").read_text())
    packages = {p["cpv"]: p for p in installed["packages"]}
    expected = {
        "sys-devel/gcc-16.2.1_p20260926": "ed27a6cc98c80a7e4d36764abfd1d8a9",
        "dev-libs/openssl-3.5.9": "52b16064cf809ed44713c5efe12b5156",
        "sys-libs/zlib-1.4": "6fb599a08b36d5cd097649987f8745ec",
        "acct-user/mail-0-r3": "eec31530def144ecae7fa6a13638a000",
    }
    for name in recipe["dependencies"]:
        expected[name] = LOCK["objects"][name]["md5"]
    for name, digest in expected.items():
        if packages.get(name, {}).get("BINPKGMD5") != digest:
            raise ValueError(f"wrong provider: {name}")
    count = 0
    for digest, name in objects.items():
        if not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError("bad digest")
        blob = root / "store" / digest[:2] / (digest + ".zst")
        with tempfile.NamedTemporaryFile() as f:
            subprocess.run(["zstd", "-dc", blob], stdout=f, check=True)
            f.seek(0)
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(f"corrupt {name}")
            info = subprocess.check_output(["readelf", "-wi", f.name], errors="replace")
            count += producers(info)
    expected_counts = {
        "exim-geoipv6-dlfunc.so": (1, 1),
        "gld": (5, 5),
        "mapson": (17, 52),
        "asmail": (10, 10),
    }
    if (len(objects), count) != expected_counts[recipe["output"]]:
        raise ValueError(f"{cpv}: unexpected input or producer count")
    print(cpv, archive, recipe["output"], len(objects), "inputs,", count, "producers -O0 -g")


if __name__ == "__main__":
    verify(sys.argv[1], Path(sys.argv[2]))
