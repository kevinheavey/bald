"""Check one raw Desktop capture against the committed lock."""
import hashlib
import json
import re
import sys
from pathlib import Path

from retry import LOCK


def check_flags(flags):
    words = flags.split()
    opt = [w for w in words if w.startswith("-O")]
    debug = [w for w in words if re.fullmatch(r"-g(?:gdb)?[0-3]?", w)]
    if opt[-1:] != ["-O0"] or debug[-1:] != ["-g"]:
        raise ValueError(f"expected final -O0 -g in {flags}")


def glibc_atexit(lines, inputs):
    # GNUjump calls atexit(SDL_Quit). Match only the base archive's exact CU.
    if len(lines) != 4 or "DW_AT_name" not in lines[2] or "DW_AT_comp_dir" not in lines[3]:
        return False
    if lines[2].split()[-1] != "atexit.c" or lines[3].split()[-1] != (
            "/var/tmp/portage/sys-libs/glibc-2.43-r7/work/glibc-2.43/stdlib"):
        return False
    producer = lines[0].rsplit(": ", 1)[-1]
    if hashlib.sha256(producer.encode()).hexdigest() != (
            "59ece737a50ae76ac188311d6c655917dce5cd8cf9cc38e0455d0f4ea5762037"):
        return False
    return any(item["path"] == "/usr/lib64/libc_nonshared.a"
               and item["sha256"] == "c238b263af7146a7b99debbb442461e08a202d49a1698b7ac4047d10556de924"
               for item in inputs)


def verify(root):
    def read(name):
        return (root / name).read_text().strip()

    cpv = root.name.replace("__", "/")
    recipe = LOCK["packages"][cpv]
    if read("status") != "0":
        raise ValueError(f"{cpv}: compile failed")
    effective = json.loads(read("effective.json"))
    archive = recipe["archive"]["file"]
    if effective["A"].split() != [archive] or read("archives").split() != [archive]:
        raise ValueError(f"{cpv}: unexpected A")
    for key in ("CFLAGS", "CXXFLAGS"):
        check_flags(effective[key])
        if not set(recipe["flags"].split()) <= set(effective[key].split()):
            raise ValueError(f"{cpv}: missing required {key}")
    if set(effective["USE"].split()) != set(recipe["release_use"].split()):
        raise ValueError(f"{cpv}: unexpected USE")
    installed = json.loads(read("records/installed.json"))
    packages = {p["cpv"]: p for p in installed["packages"]}
    objects = LOCK["objects"] | recipe.get("variants", {})
    for name in recipe["dependencies"]:
        pkg, pin = packages[name], objects[name]
        if (pkg["BINPKGMD5"] != pin["md5"]
                or set(pkg["USE"].split()) != set(pin["use"].split())):
            raise ValueError(f"{cpv}: wrong binary for {name}")
    target = cpv.split("/")[1].split("-")[0]
    if target == "micropolis":
        target = "sim"
    records = (json.loads(p.read_text()) for p in (root / "records/links-bfd").glob("*.json"))
    digest = read("executable.sha256")
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError(f"{cpv}: invalid executable digest")
    link = next((r for r in records if r["exit"] == 0 and r.get("output_sha256") == digest
                 and Path(r["output"]).name == target), None)
    if link is None:
        raise ValueError(f"{cpv}: missing successful {target} link")
    lines = read("producers").splitlines()
    count = 0
    system = False
    for index, line in enumerate(lines):
        if "DW_AT_producer" not in line:
            continue
        if target == "gnujump" and not system and glibc_atexit(lines[index:index+4], link["inputs"]):
            system = True
            continue
        check_flags(line)
        count += 1
    expected = {"xvile": 60, "gnujump": 20, "sim": 141, "ratpoison": 23}
    if count != expected[target] or system != (target == "gnujump"):
        raise ValueError(f"{cpv}: unexpected DWARF counts {count} target, {int(system)} glibc")
    print(cpv, archive, effective["CFLAGS"], count, "target producers,", int(system), "glibc")


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        verify(Path(arg))
