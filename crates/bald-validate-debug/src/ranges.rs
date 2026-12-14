//! DWARF field equality alone cannot establish that a PC range belongs to
//! a function. Read the resulting units and range lists as a debugger would.
use crate::{Functions, bad, find, unsupported};
use bald_validate::Error;
use bald_validate_elf::Elf;
use gimli::{Dwarf, EndianSlice, LittleEndian, SectionId};
use std::collections::{BTreeMap, BTreeSet};

fn malformed(e: gimli::Error) -> Error {
    bad(&e.to_string())
}

// Discarded functions can have identical zero-based extents. Account
// for every one in the CU, address index and line sequences.
#[derive(Clone)]
struct Extents(BTreeMap<(u64, u64), usize>);

impl Extents {
    fn new(functions: &Functions<'_>) -> Self {
        let mut counts = BTreeMap::new();
        for f in functions.values() {
            *counts.entry((f.start, f.end)).or_default() += 1;
        }
        Self(counts)
    }

    fn take(&mut self, start: u64, end: u64) -> bool {
        let Some(count) = self.0.get_mut(&(start, end)) else { return false };
        *count -= 1;
        if *count == 0 {
            self.0.remove(&(start, end));
        }
        true
    }
}

pub(super) fn check(
    objects: &[Elf<'_>],
    debug: &Elf<'_>,
    code: &[Functions<'_>],
    mut dwo: BTreeMap<&[u8], &[u8]>,
) -> Result<(usize, usize), Error> {
    let dwarf = Dwarf::load(|id: SectionId| {
        let bytes = debug.sections.iter().find(|s| s.name == id.name().as_bytes()).map_or(&[][..], |s| s.data);
        Ok(EndianSlice::new(bytes, LittleEndian))
    })
    .map_err(malformed)?;
    let mut units = dwarf.units();
    let mut lines = 0;
    let mut inline = 0;
    let mut aranges = dwarf.debug_aranges.headers();
    for (object, functions) in objects.iter().zip(code) {
        let header = units.next().map_err(malformed)?.ok_or_else(|| bad("missing compilation unit"))?;
        if header.version() != 5
            || header.address_size() != 8
            || header.length_including_self() != find(object, b".debug_info")?.data.len()
        {
            return Err(unsupported("one complete DWARF 5 unit per object required"));
        }
        let mut extents = Extents::new(functions);
        if object.sections.iter().any(|s| s.name == b".debug_aranges") {
            let set = aranges.next().map_err(malformed)?.ok_or_else(|| bad("missing address index"))?;
            if set.debug_info_offset().0 != header.offset().0 || set.encoding().address_size != 8 {
                return Err(bad("address index names wrong unit"));
            }
            let mut expected = extents.clone();
            let mut rows = set.entries();
            while let Some(row) = rows.next().map_err(malformed)? {
                let r = row.range();
                if !expected.take(r.begin, r.end) {
                    return Err(bad("wrong address index range"));
                }
            }
            if !expected.0.is_empty() {
                return Err(bad("incomplete address index"));
            }
        }
        let unit = dwarf.unit(header).map_err(malformed)?;
        let mut cu_extents = extents.clone();
        let mut cu = dwarf.unit_ranges(&unit).map_err(malformed)?;
        while let Some(r) = cu.next().map_err(malformed)? {
            if !cu_extents.take(r.begin, r.end) {
                return Err(bad("wrong compilation-unit range"));
            }
        }
        if !cu_extents.0.is_empty() {
            return Err(bad("missing compilation-unit range"));
        }
        // The input field check establishes the line program bytes. Also
        // execute that program and check the address intervals as a debugger
        // sees them. Each sequence here spans an entire input section.
        let program = unit.line_program.clone().ok_or_else(|| unsupported("missing line program"))?;
        let mut rows = program.rows();
        let mut active = None;
        while let Some((header, row)) = rows.next_row().map_err(malformed)? {
            let addr = row.address();
            if row.end_sequence() {
                let Some((start, last)) = active.take() else { return Err(bad("empty line sequence")) };
                if addr < last || !extents.take(start, addr) {
                    return Err(bad("wrong line sequence extent"));
                }
            } else {
                let (start, last) = active.unwrap_or((addr, addr));
                if addr < last || row.file(header).is_none() {
                    return Err(bad("invalid line row"));
                }
                active = Some((start, addr));
                lines += 1;
            }
        }
        if active.is_some() || !extents.0.is_empty() {
            return Err(bad("incomplete line sequences"));
        }
        inline += match unit.header.type_() {
            gimli::UnitType::Compilation => subprograms(&dwarf, &unit, functions)?,
            gimli::UnitType::Skeleton(id) => {
                let name = unit.dwo_name().map_err(malformed)?.ok_or_else(|| bad("missing DWO name"))?;
                let name = dwarf.attr_string(&unit, name).map_err(malformed)?;
                let data = dwo.remove(name.slice()).ok_or_else(|| unsupported("missing compiler DWO input"))?;
                let elf = bald_validate_elf::parse(data).map_err(|e| unsupported(&e.to_string()))?;
                if elf.kind != 1 || !elf.relas.is_empty() {
                    return Err(unsupported("expected unrelocated split DWARF object"));
                }
                let mut split = Dwarf::load(|section: SectionId| {
                    let data = match section.dwo_name() {
                        None => &[][..],
                        Some(name) => {
                            let mut parts = elf.sections.iter().filter(|s| s.name == name.as_bytes());
                            let bytes = parts.next().map_or(&[][..], |s| s.data);
                            if parts.next().is_some() {
                                return Err(unsupported("duplicate DWO section"));
                            }
                            bytes
                        }
                    };
                    Ok(EndianSlice::new(data, LittleEndian))
                })?;
                split.make_dwo(&dwarf);
                let mut units = split.units();
                let header = units.next().map_err(malformed)?.ok_or_else(|| unsupported("missing DWO unit"))?;
                if header.type_() != gimli::UnitType::SplitCompilation(id)
                    || header.encoding() != unit.header.encoding()
                    || units.next().map_err(malformed)?.is_some()
                {
                    return Err(bad("wrong split compilation unit"));
                }
                let mut child = split.unit(header).map_err(malformed)?;
                child.copy_relocated_attributes(&unit);
                subprograms(&split, &child, functions)?
            }
            gimli::UnitType::Type { .. }
            | gimli::UnitType::Partial
            | gimli::UnitType::SplitCompilation(_)
            | gimli::UnitType::SplitType { .. } => return Err(unsupported("expected compilation or skeleton unit")),
        };
    }
    if !dwo.is_empty() {
        return Err(unsupported("unused compiler DWO input"));
    }
    if aranges.next().map_err(malformed)?.is_some() {
        return Err(bad("extra address index"));
    }
    if units.next().map_err(malformed)?.is_some() {
        return Err(bad("extra compilation unit"));
    }
    Ok((lines, inline))
}

type Reader<'a> = EndianSlice<'a, LittleEndian>;

fn subprograms<'a>(
    dwarf: &Dwarf<Reader<'a>>,
    unit: &gimli::Unit<Reader<'a>>,
    functions: &Functions<'_>,
) -> Result<usize, Error> {
    let mut expected =
        functions.values().flat_map(|s| &s.functions).map(|f| (f.name, f.start, f.end)).collect::<BTreeSet<_>>();
    let mut entries = unit.entries();
    let mut current = None;
    let mut inline = 0;
    while let Some(entry) = entries.next_dfs().map_err(malformed)? {
        if let Some((depth, _, _)) = current
            && entry.depth() <= depth
        {
            current = None;
        }
        if entry.tag() == gimli::DW_TAG_inlined_subroutine {
            let Some((_, start, end)) = current else { return Err(bad("inline outside function")) };
            let mut ranges = dwarf.die_ranges(unit, entry).map_err(malformed)?;
            while let Some(r) = ranges.next().map_err(malformed)? {
                if r.begin < start || r.begin > r.end || r.end > end {
                    return Err(bad("inline range escapes function"));
                }
                if start != 0 && r.begin != r.end {
                    inline += 1;
                }
            }
        }
        if entry.tag() != gimli::DW_TAG_subprogram {
            continue;
        }
        let mut ranges = dwarf.die_ranges(unit, entry).map_err(malformed)?;
        let Some(r) = ranges.next().map_err(malformed)? else { continue };
        let name = entry
            .attr_value(gimli::DW_AT_linkage_name)
            .or_else(|| entry.attr_value(gimli::DW_AT_name))
            .ok_or_else(|| unsupported("unnamed DWARF function"))?;
        let name = dwarf.attr_string(unit, name).map_err(malformed)?;
        if !expected.remove(&(name.slice(), r.begin, r.end)) || ranges.next().map_err(malformed)?.is_some() {
            return Err(bad("subprogram name or range disagrees with final function"));
        }
        current = Some((entry.depth(), r.begin, r.end));
    }
    if !expected.is_empty() {
        return Err(bad("missing subprogram range"));
    }
    Ok(inline)
}
