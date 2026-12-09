#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyelftools"]
# ///
"""Compare two ELF outputs up to the order of their symbols.

Sections that hold no symbol index or string-table offset must be
byte-equal. Symbol tables compare as multisets of (name, value, size, type,
binding, visibility, section name), locals and globals apart, with
`.gnu.version` paired to `.dynsym`; relocation sections as multisets of
(offset, type, symbol name, addend); `.dynamic` by tag with string entries
resolved; string tables, hash tables and the build ID by what the above
already covers (hash tables by size). Exits 0 when equal, 1 with a report
otherwise.
"""

from __future__ import annotations

import argparse
import collections
import sys

from elftools.elf.dynamic import DynamicSection
from elftools.elf.elffile import ELFFile
from elftools.elf.relocation import RelocationSection
from elftools.elf.sections import SymbolTableSection

# Sections whose bytes follow symbol order or string-table layout.
ORDERED = {
    ".symtab",
    ".strtab",
    ".dynsym",
    ".dynstr",
    ".gnu.hash",
    ".hash",
    ".gnu.version",
    ".note.gnu.build-id",
    ".dynamic",
}


def section_name(elf: ELFFile, index) -> str:
    if isinstance(index, str):
        return index
    if 0 < index < elf.num_sections():
        return elf.get_section(index).name
    return str(index)


def symbols(elf: ELFFile, table: SymbolTableSection, versions=None):
    local, other = collections.Counter(), collections.Counter()
    for i, sym in enumerate(table.iter_symbols()):
        key = (
            sym.name,
            sym["st_value"],
            sym["st_size"],
            sym["st_info"]["type"],
            sym["st_info"]["bind"],
            sym["st_other"]["visibility"],
            section_name(elf, sym["st_shndx"]),
        )
        if versions is not None:
            key += (versions(i),)
        (local if sym["st_info"]["bind"] == "STB_LOCAL" else other)[key] += 1
    return local, other


def relocations(section: RelocationSection, table):
    out = collections.Counter()
    for rel in section.iter_relocations():
        name = table.get_symbol(rel["r_info_sym"]).name if table is not None and rel["r_info_sym"] else ""
        out[(rel["r_offset"], rel["r_info_type"], name, rel.entry.get("r_addend", 0))] += 1
    return out


def dynamic(section: DynamicSection):
    out = collections.Counter()
    for tag in section.iter_tags():
        name = tag.entry.d_tag
        value = None
        for attr in ("needed", "soname", "rpath", "runpath", "auxiliary", "filter"):
            if hasattr(tag, attr):
                value = getattr(tag, attr)
        if value is None:
            value = tag.entry.d_val
            # Addresses of sections whose size follows the string table.
            if name in ("DT_STRSZ",):
                value = "strsz"
        out[(name, value)] += 1
    return out


def versym(elf: ELFFile):
    section = elf.get_section_by_name(".gnu.version")
    if section is None:
        return None
    entries = [entry["ndx"] for entry in section.iter_symbols()]
    return lambda i: entries[i] if i < len(entries) else None


def diff_counters(label: str, a: collections.Counter, b: collections.Counter, report: list[str], limit: int = 8):
    if a == b:
        return
    only_a, only_b = a - b, b - a
    report.append(f"{label}: {sum(only_a.values())} only in A, {sum(only_b.values())} only in B")
    for key in list(only_a)[:limit]:
        report.append(f"  A {key}")
    for key in list(only_b)[:limit]:
        report.append(f"  B {key}")


def compare(path_a: str, path_b: str) -> list[str]:
    report: list[str] = []
    with open(path_a, "rb") as fa, open(path_b, "rb") as fb:
        a, b = ELFFile(fa), ELFFile(fb)
        if dict(a.header) != dict(b.header):
            report.append(f"ELF headers differ: {dict(a.header)} vs {dict(b.header)}")
        segs_a = [dict(s.header) for s in a.iter_segments()]
        segs_b = [dict(s.header) for s in b.iter_segments()]
        if segs_a != segs_b:
            report.append("program headers differ")
        secs_a = {s.name: s for s in a.iter_sections()}
        secs_b = {s.name: s for s in b.iter_sections()}
        if [s.name for s in a.iter_sections()] != [s.name for s in b.iter_sections()]:
            report.append("section lists differ")
        for name, sa in secs_a.items():
            sb = secs_b.get(name)
            if sb is None:
                continue
            ha, hb = dict(sa.header), dict(sb.header)
            for field in ("sh_type", "sh_flags", "sh_addr", "sh_offset", "sh_size", "sh_addralign", "sh_entsize"):
                if ha[field] != hb[field] and not (field == "sh_size" and name in (".strtab", ".dynstr")):
                    report.append(f"{name}: {field} {ha[field]:#x} vs {hb[field]:#x}")
            if isinstance(sa, SymbolTableSection):
                va = versym(a) if name == ".dynsym" else None
                vb = versym(b) if name == ".dynsym" else None
                la, ga = symbols(a, sa, va)
                lb, gb = symbols(b, sb, vb)
                diff_counters(f"{name} locals", la, lb, report)
                diff_counters(f"{name} globals", ga, gb, report)
                if ha["sh_info"] != hb["sh_info"]:
                    report.append(f"{name}: sh_info {ha['sh_info']} vs {hb['sh_info']}")
            elif isinstance(sa, RelocationSection):
                ta = a.get_section(ha["sh_link"]) if ha["sh_link"] else None
                tb = b.get_section(hb["sh_link"]) if hb["sh_link"] else None
                diff_counters(f"{name}", relocations(sa, ta), relocations(sb, tb), report)
            elif isinstance(sa, DynamicSection):
                diff_counters(f"{name}", dynamic(sa), dynamic(sb), report)
            elif name not in ORDERED and ha["sh_type"] != "SHT_NOBITS":
                if sa.data() != sb.data():
                    da, db = sa.data(), sb.data()
                    first = next((i for i, (x, y) in enumerate(zip(da, db)) if x != y), min(len(da), len(db)))
                    report.append(f"{name}: bytes differ (first at +{first:#x})")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("a")
    parser.add_argument("b")
    args = parser.parse_args()
    report = compare(args.a, args.b)
    if report:
        print("\n".join(report))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
