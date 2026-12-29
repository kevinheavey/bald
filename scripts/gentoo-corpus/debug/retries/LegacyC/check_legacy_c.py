"""Check private --mode compare captures against the measured LegacyC results."""
import hashlib
import io
import json
import sys
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile

import retry


def check_object(root, item):
    digest = item["sha256"]
    blob = root / "store" / digest[:2] / (digest + ".zst")
    data = zstandard.ZstdDecompressor().decompress(blob.read_bytes(), max_output_size=item["size"])
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"corrupt object {blob}")
    elf = ELFFile(io.BytesIO(data))
    if not elf.get_section_by_name(".debug_info"):
        raise ValueError(f"no debug information in {blob}")
    units = list(elf.get_dwarf_info().iter_CUs())
    if not units:
        raise ValueError(f"no compilation units in {blob}")
    for unit in units:
        producer = unit.get_top_DIE().attributes["DW_AT_producer"].value.decode()
        if not {"16.2.1", "-O0", "-g", "-std=gnu17"} <= set(producer.split()):
            raise ValueError(f"{blob}: {producer}")


def check_capture(root, expected):
    seen = {}
    for path in (root / "records/links-bfd").glob("*.json"):
        record = json.loads(path.read_text())
        name = Path(record["output"]).name
        if name not in expected:
            continue
        # libowfat also calls the trysl and tryn2i feature probes "t".
        if name == "t" and not {"t.o", "libowfat.a"} <= {i["path"] for i in record["inputs"]}:
            continue
        if record["exit"] or name in seen:
            raise ValueError(f"failed or duplicate target {path}")
        objects = {i["path"]: i for i in record["inputs"]
                   if i["path"].endswith(".o") and not i["path"].startswith(("/usr/", "/lib"))}
        for item in objects.values():
            check_object(root, item)
        seen[name] = len(objects)
    if seen != expected:
        raise ValueError(f"{root}: expected {expected}, got {seen}")


def main(out):
    results = json.loads((retry.HERE / "results.json").read_text())
    for cpv in (out / "seed/packages").read_text().splitlines():
        result = results[cpv]
        slug = cpv.replace("/", "__")
        baseline = out / "baseline" / slug
        root = out / "gnu17" / slug
        log = Path(str(baseline) + ".log").read_text(errors="replace")
        if int((baseline / "status").read_text()) != 1 or result["error"] not in log:
            raise ValueError(f"{cpv}: baseline failure changed")
        if cpv == retry.VOICE:
            log = Path(str(root) + ".log").read_text(errors="replace")
            if int((root / "status").read_text()) != 1 or "incomplete typedef ‘WINDOW’" not in log:
                raise ValueError(f"{cpv}: GNU17-only failure changed")
            root = out / "accessor" / slug
        if int((root / "status").read_text()) != 0:
            raise ValueError(f"{cpv}: retry failed")
        retry.verify_flags(json.loads((root / "effective.json").read_text()), "gnu17")
        check_capture(root, result["links"])
        print(cpv, result["links"])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
