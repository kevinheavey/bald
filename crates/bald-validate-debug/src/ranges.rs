//! DWARF field equality alone cannot establish that a PC range belongs to
//! a function. Read the resulting units and range lists as a debugger would.
use crate::{Functions, bad, find, unsupported};
use bald_validate::Error;
use bald_validate_elf::Elf;
use gimli::{Dwarf, EndianSlice, LittleEndian, SectionId};
use std::collections::BTreeSet;

fn malformed(e: gimli::Error) -> Error {
    bad(&e.to_string())
}

pub(super) fn check(objects: &[Elf<'_>], debug: &Elf<'_>, code: &[Functions<'_>]) -> Result<usize, Error> {
    let dwarf = Dwarf::load(|id: SectionId| {
        let bytes = debug.sections.iter().find(|s| s.name == id.name().as_bytes()).map_or(&[][..], |s| s.data);
        Ok(EndianSlice::new(bytes, LittleEndian))
    })
    .map_err(malformed)?;
    let mut units = dwarf.units();
    let mut lines = 0;
    let mut aranges = dwarf.debug_aranges.headers();
    for (object, functions) in objects.iter().zip(code) {
        let header = units.next().map_err(malformed)?.ok_or_else(|| bad("missing compilation unit"))?;
        if header.version() != 5
            || header.address_size() != 8
            || header.length_including_self() != find(object, b".debug_info")?.data.len()
        {
            return Err(unsupported("one complete DWARF 5 unit per object required"));
        }
        if object.sections.iter().any(|s| s.name == b".debug_aranges") {
            let set = aranges.next().map_err(malformed)?.ok_or_else(|| bad("missing address index"))?;
            if set.debug_info_offset().0 != header.offset().0 || set.encoding().address_size != 8 {
                return Err(bad("address index names wrong unit"));
            }
            let mut expected = functions.values().map(|f| (f.start, f.end)).collect::<BTreeSet<_>>();
            let mut rows = set.entries();
            while let Some(row) = rows.next().map_err(malformed)? {
                let r = row.range();
                if !expected.remove(&(r.begin, r.end)) {
                    return Err(bad("wrong address index range"));
                }
            }
            if !expected.is_empty() {
                return Err(bad("incomplete address index"));
            }
        }
        let unit = dwarf.unit(header).map_err(malformed)?;
        let mut extents = functions.values().map(|f| (f.start, f.end)).collect::<BTreeSet<_>>();
        let mut cu = dwarf.unit_ranges(&unit).map_err(malformed)?;
        while let Some(r) = cu.next().map_err(malformed)? {
            if !extents.remove(&(r.begin, r.end)) {
                return Err(bad("wrong compilation-unit range"));
            }
        }
        if !extents.is_empty() {
            return Err(bad("missing compilation-unit range"));
        }
        // The input field check establishes the line program bytes. Also
        // execute that program and check the address intervals as a debugger
        // sees them. Here each function occupies its own input section.
        let program = unit.line_program.clone().ok_or_else(|| unsupported("missing line program"))?;
        let mut rows = program.rows();
        let mut extents = functions.values().map(|f| (f.start, f.end)).collect::<std::collections::BTreeMap<_, _>>();
        let mut active = None;
        while let Some((header, row)) = rows.next_row().map_err(malformed)? {
            let addr = row.address();
            if row.end_sequence() {
                let Some((_, end)) = active.take() else { return Err(bad("empty line sequence")) };
                if addr != end {
                    return Err(bad("wrong line sequence end"));
                }
            } else {
                let (last, end) = match active {
                    Some(bounds) => bounds,
                    None => (addr, extents.remove(&addr).ok_or_else(|| bad("wrong line sequence start"))?),
                };
                // GCC can emit a zero-length row at the exclusive end.
                if addr < last || addr > end || row.file(header).is_none() {
                    return Err(bad("invalid line row"));
                }
                active = Some((addr, end));
                lines += 1;
            }
        }
        if active.is_some() || !extents.is_empty() {
            return Err(bad("incomplete line sequences"));
        }
        let mut expected = functions.values().map(|f| (f.name, f.start, f.end)).collect::<BTreeSet<_>>();
        let mut entries = unit.entries();
        while let Some(entry) = entries.next_dfs().map_err(malformed)? {
            if entry.tag() != gimli::DW_TAG_subprogram {
                continue;
            }
            let mut ranges = dwarf.die_ranges(&unit, entry).map_err(malformed)?;
            let Some(r) = ranges.next().map_err(malformed)? else { continue };
            let name = entry.attr_value(gimli::DW_AT_name).ok_or_else(|| unsupported("unnamed DWARF function"))?;
            let name = dwarf.attr_string(&unit, name).map_err(malformed)?;
            if !expected.remove(&(name.slice(), r.begin, r.end)) || ranges.next().map_err(malformed)?.is_some() {
                return Err(bad("subprogram name or range disagrees with final function"));
            }
        }
        if !expected.is_empty() {
            return Err(bad("missing subprogram range"));
        }
    }
    if aranges.next().map_err(malformed)?.is_some() {
        return Err(bad("extra address index"));
    }
    if units.next().map_err(malformed)?.is_some() {
        return Err(bad("extra compilation unit"));
    }
    Ok(lines)
}
