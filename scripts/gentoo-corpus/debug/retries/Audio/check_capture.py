"""Check raw Audio captures before handing them off for replay."""
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
import sys


def verify(root):
    recipe = json.loads((root / "retry.json").read_text())
    cpv = recipe["archive"]["cpv"]
    target = cpv.split("/")[1].split("-")[0]
    effective = json.loads((root / "effective.json").read_text())
    for key in ("CFLAGS", "CXXFLAGS"):
        if effective[key] != recipe["flags"]:
            raise ValueError(f"{cpv}: unexpected {key} {effective[key]}")
    if set(effective["USE"].split()) != set(recipe["release_use"].split()):
        raise ValueError(f"{cpv}: unexpected USE {effective['USE']}")
    installed = json.loads((root / "records/installed.json").read_text())
    packages = {p["cpv"]: p for p in installed["packages"]}
    for name, dep in recipe["objects"].items():
        if packages[name]["BINPKGMD5"] != dep["md5"]:
            raise ValueError(f"{cpv}: wrong binary for {name}")
    if (root / "status").read_text().strip() != "0":
        raise ValueError(f"{cpv}: compile failed")
    outputs = set()
    objects = {}
    for path in (root / "records/links-bfd").glob("*.json"):
        record = json.loads(path.read_text())
        if record["exit"] == 0 and record.get("output_sha256"):
            output = Path(record["output"]).name
            outputs.add(output)
            if output == target or output.endswith((".bfio", ".bflogic")):
                for item in record["inputs"]:
                    path = Path(item["path"])
                    if path.suffix == ".o" and not path.is_absolute():
                        objects[item["sha256"]] = path.name
    required = {target}
    if target == "brutefir":
        required.update(("alsa.bfio", "jack.bfio", "oss.bfio", "file.bfio", "cli.bflogic", "eq.bflogic"))
    if required - outputs:
        raise ValueError(f"{cpv}: missing successful links {sorted(required - outputs)}")
    if not objects:
        raise ValueError(f"{cpv}: no direct objects")
    resources = []
    for digest, name in objects.items():
        if not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError("invalid object digest")
        blob = root / "store" / digest[:2] / (digest + ".zst")
        with tempfile.NamedTemporaryFile() as f:
            subprocess.run(["zstd", "-dc", blob], check=True, stdout=f)
            f.seek(0)
            if hashlib.file_digest(f, "sha256").hexdigest() != digest:
                raise ValueError(f"{cpv}: corrupt {name}")
            sections = subprocess.check_output(["readelf", "-SW", f.name])
        if b".debug_info" not in sections:
            if target == "snipes" and re.fullmatch(r"bitm[0-9]+x[0-9]+\.o", name):
                resources.append(name)
            else:
                raise ValueError(f"{cpv}: no debug_info in {name}")
    print(cpv, effective["CFLAGS"], sorted(required), len(objects), "objects,",
          len(resources), "bitmap resources without DWARF")


if __name__ == "__main__":
    for directory in sys.argv[1:]:
        verify(Path(directory))
