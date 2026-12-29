#!/usr/bin/env python3
"""Diagnose GCC TLS DWARF reader failures. Never authorizes shard inclusion."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from elftools.common.exceptions import ELFRelocationError
from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection


WARNING = "readelf: Warning: unable to apply unsupported reloc type 21 to section .debug_info"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def readelf(data):
    # Always inspect the original bytes. Disable separate debug file lookup.
    with tempfile.NamedTemporaryFile() as f:
        f.write(data)
        f.flush()
        result = subprocess.run(
            ["readelf", "-wN", "-wi", "--dwarf-depth=1", f.name],
            capture_output=True, check=True, timeout=60, encoding="utf-8",
            env=dict(os.environ, LC_ALL="C", DEBUGINFOD_URLS=""),
        )
    units = []
    for line in result.stdout.splitlines():
        if match := re.fullmatch(r"  Compilation Unit @ offset (\w+):", line):
            units.append([int(match[1], 0)])
        elif re.match(r" <0><[0-9a-f]+>:", line):
            require(units and len(units[-1]) == 1 and line.endswith("(DW_TAG_compile_unit)"),
                    "unexpected readelf root")
            units[-1].append("DW_TAG_compile_unit")
        elif re.match(r"\s*<[0-9a-f]+>\s+DW_AT_producer\s*:", line):
            require(units and len(units[-1]) == 2, "unexpected readelf producer")
            units[-1].append(line.split(": ")[-1].strip())
    return units, result.stderr.splitlines()


def tls_copy(elf, data):
    # Limit the experiment to ELF64 Rela entries for .debug_info.
    # R_X86_64_NONE in this private copy leaves the eight-byte operand intact.
    # Re-run normal relocation processing so any other unsupported type fails.
    section = elf.get_section_by_name(".rela.debug_info")
    require(isinstance(section, RelocationSection) and section.is_RELA()
            and section["sh_entsize"] == 24
            and section["sh_info"] == elf.get_section_index(".debug_info"),
            "unexpected relocation section")
    info = elf.get_section(section["sh_info"])
    symbols = elf.get_section(section["sh_link"])
    copy = bytearray(data)
    sites = {}
    spans = []
    for index, rel in enumerate(section.iter_relocations()):
        offset, kind = rel["r_offset"], rel["r_info_type"]
        width = {1: 8, 2: 4, 10: 4, 11: 4, 21: 8}.get(kind)
        require(width and offset + width <= info.data_size,
                f"unexpected relocation {kind} at {offset}")
        spans.append((offset, offset + width))
        if kind == 21:
            symbol = symbols.get_symbol(rel["r_info_sym"])
            require(symbol["st_info"]["type"] == "STT_TLS" and rel["r_addend"] == 0,
                    "unexpected DTPOFF32 symbol or addend")
            sites[offset] = symbol.name
            pos = section["sh_offset"] + index * 24 + 8
            require(pos + 4 <= len(data), "truncated relocation")
            copy[pos:pos + 4] = bytes(4)
    spans.sort()
    require(sites and all(a[1] <= b[0] for a, b in zip(spans, spans[1:])),
            "missing or overlapping TLS relocations")
    result = ELFFile(io.BytesIO(copy))
    require(result.get_section_by_name(".debug_info").data() == info.data(),
            "relocations overlap debug data")
    return result, sites


def inspect(data):
    elf = ELFFile(io.BytesIO(data))
    require(data[:6] == b"\x7fELF\x02\x01" and elf["e_machine"] == "EM_X86_64"
            and elf["e_type"] == "ET_REL", "expected little-endian x86-64 ET_REL")
    info = elf.get_section_by_name(".debug_info")
    require(info and info["sh_type"] == "SHT_PROGBITS"
            and info["sh_size"] > 0, "missing or unsupported .debug_info")
    names = [s.name for s in elf.iter_sections()]
    require(names.count(".debug_info") == 1 and names.count(".rela.debug_info") <= 1,
            "ambiguous debug sections")
    sites = {}
    try:
        dwarf = elf.get_dwarf_info(follow_links=False)
    except ELFRelocationError as error:
        if str(error) != "Unsupported relocation type: 21":
            raise
        copy, sites = tls_copy(elf, data)
        dwarf = copy.get_dwarf_info(follow_links=False)

    units = []
    confirmed = set()
    for cu in dwarf.iter_CUs():
        root = cu.get_top_DIE()
        producer = root.attributes["DW_AT_producer"].value.decode()
        flags = producer.split()
        require(root.tag == "DW_TAG_compile_unit" and "-g" in flags
                and [f for f in flags if f.startswith("-O")][-1:] == ["-O0"],
                "expected compile unit with -g and effective -O0")
        units.append([cu.cu_offset, root.tag, producer])
        if sites:
            for die in cu.iter_DIEs():
                attr = die.attributes.get("DW_AT_location")
                # One-byte length, DW_OP_const8u, operand, then
                # DW_OP_form_tls_address or DW_OP_GNU_push_tls_address.
                if (attr and attr.form == "DW_FORM_exprloc"
                        and attr.value[:-1] == [14] + [0] * 8
                        and attr.value[-1] in (0x9b, 0xe0)):
                    confirmed.add(attr.offset + 2)
    require(units and sites.keys() <= confirmed, "no CU or unconfirmed TLS location")
    independent, warnings = readelf(data)
    require(independent == units, "GNU readelf CU/producer disagreement")
    require(not warnings or (sites and warnings == [WARNING]), f"readelf: {warnings}")
    return dict(classification="tls_reader_gap" if sites else "ordinary",
                debug_info_bytes=info["sh_size"], cu_count=len(units),
                producers=[u[2] for u in units], dtpoff32=sites, warnings=warnings)


def unpack(blob):
    # ld-capture can store multiple complete, concatenated frames.
    import zstandard

    decoder = zstandard.ZstdDecompressor()
    data = bytearray()
    frame = decoder.decompressobj()
    for start in range(0, len(blob), 131072):
        pending = blob[start:start + 131072]
        while pending:
            if frame.eof:
                frame = decoder.decompressobj()
            data.extend(frame.decompress(pending))
            pending = frame.unused_data
    require(blob and frame.eof, "empty or truncated frame")
    return bytes(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("objects", nargs="+", type=Path, help="raw .o or capture store .zst")
    failed = False
    for path in parser.parse_args().objects:
        row = {"object": str(path)}
        try:
            data = path.read_bytes()
            if path.suffix == ".zst":
                data = unpack(data)
                require(hashlib.sha256(data).hexdigest() == path.stem, "store hash mismatch")
            row["sha256"] = hashlib.sha256(data).hexdigest()
            row.update(inspect(data))
        except Exception as error:
            row.update(classification="unresolved", error=f"{type(error).__name__}: {error}")
            failed = True
        print(json.dumps(row))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
