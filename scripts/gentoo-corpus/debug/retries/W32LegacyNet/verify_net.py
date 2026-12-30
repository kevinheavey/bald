"""Verify the Portage archive witness and actual direct objects of each selected link."""
import hashlib
import io
import json
import re
from pathlib import Path

import zstandard
from elftools.elf.elffile import ELFFile


def verify_flags(flags):
    words = flags.split()
    if ([w for w in words if w.startswith("-O")] != ["-O0"]
            or {w for w in words if re.fullmatch(r"-g(?:gdb)?[0-9]*", w)} != {"-g"}):
        raise ValueError(f"unexpected debug flags {flags}")


def verify_object(root, item, empty, flag):
    digest = item["sha256"]
    blob = root / "store" / digest[:2] / (digest + ".zst")
    data = zstandard.ZstdDecompressor().decompress(blob.read_bytes(), max_output_size=item["size"])
    if len(data) != item["size"] or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"bad object {blob}")
    elf = ELFFile(io.BytesIO(data))
    if elf["e_type"] != "ET_REL":
        raise ValueError(f"not a relocatable object {blob}")
    if item["path"] in empty:
        # GCC keeps the producer string for conditionally empty translations.
        if any(s["sh_flags"] & 2 and s["sh_size"] and s["sh_type"] != "SHT_NOTE"
               for s in elf.iter_sections()):
            raise ValueError(f"unexpected allocated bytes in {blob}")
        producers = [elf.get_section_by_name(".debug_str").data().rstrip(b"\0").decode()]
    else:
        if not elf.get_section_by_name(".debug_info"):
            raise ValueError(f"no debug object {blob}")
        producers = [unit.get_top_DIE().attributes["DW_AT_producer"].value.decode()
                     for unit in elf.get_dwarf_info().iter_CUs()]
    if not producers:
        raise ValueError(f"missing producer {blob}")
    for producer in producers:
        if not producer.startswith("GNU C") or "16.2.1" not in producer.split():
            raise ValueError(f"unexpected compiler {producer}")
        if flag and flag not in producer.split():
            raise ValueError(f"unexpected dialect {producer}")
        verify_flags(producer)


def verify_capture(root, pin, use, mode="retry"):
    if int((root / "status").read_text()):
        raise ValueError(f"compile failed in {root}")
    env = json.loads((root / "effective.json").read_text())
    if env["A"] != pin["archive"] or (root / "archives").read_text().strip() != env["A"]:
        raise ValueError(f"archive mismatch {env['A']}")
    if set(env["USE"].split()) != set(use.split()):
        raise ValueError(f"USE mismatch {env['USE']}")
    verify_flags(env["CFLAGS"])
    flag = pin["cflag"] if mode == "retry" else None
    if flag and flag not in env["CFLAGS"].split():
        raise ValueError(f"missing {flag}")
    if env["LDFLAGS"] != "-Wl,-O1 -Wl,--as-needed -Wl,-z,pack-relative-relocs":
        raise ValueError("linker flags changed")
    seen = {}
    for path in (root / "records/links-bfd").glob("*.json"):
        record = json.loads(path.read_text())
        name = Path(record["output"]).name
        if name not in pin["links"]:
            continue
        if record["exit"] or name in seen:
            raise ValueError(f"failed or duplicate link {path}")
        objects = [i for i in record["inputs"] if i["path"].endswith(".o")
                   and not i["path"].startswith(("/usr/", "/lib"))]
        for item in objects:
            verify_object(root, item, pin.get("empty", []), flag)
        seen[name] = len(objects)
    if seen != pin["links"]:
        raise ValueError(f"{root}: expected {pin['links']}, got {seen}")
    return seen
