//! What an incremental link that lays objects out again leaves of their old
//! debug information: units, address-range sets, frame descriptions and name
//! sets that describe nothing and that every reader passes over.
use bald_validate_elf::{ReadError, Section};

pub fn read(data: &[u8], at: usize, width: usize) -> Option<u64> {
    let mut bytes = [0; 8];
    bytes[..width].copy_from_slice(data.get(at..at.checked_add(width)?)?);
    Some(u64::from_le_bytes(bytes))
}

/// Check what `section` holds outside the contributions at `spans`: emptied
/// units and records, or older bytes nothing reaches. Whether it has any
/// emptied unit.
pub fn emptied(section: &Section<'_>, spans: &[(u64, u64)], sections: &[Section<'_>]) -> Result<bool, ReadError> {
    let header: Option<usize> = match section.name {
        b".debug_info" => Some(0),
        b".debug_aranges" => Some(12),
        b".debug_pubnames" | b".debug_pubtypes" | b".debug_gnu_pubnames" | b".debug_gnu_pubtypes" => Some(14),
        b".debug_frame" => Some(16),
        _ => None,
    };
    let Some(keep) = header else { return Ok(false) };
    let data = section.data;
    let abbrev = sections.iter().find(|s| s.name == b".debug_abbrev").map_or(&[][..], |s| s.data);
    let mut any = false;
    let mut at = 0usize;
    let mut next = spans.iter().peekable();
    while at < data.len() {
        if let Some(&&(start, end)) = next.peek() {
            let start = usize::try_from(start).map_err(|_| "DWARF offset overflow")?;
            if at >= start {
                at = usize::try_from(end).map_err(|_| "DWARF offset overflow")?;
                next.next();
                continue;
            }
            // Alignment padding before a contribution.
            if start - at < 8 && data[at..start].iter().all(|&b| b == 0) {
                at = start;
                continue;
            }
        }
        let length = read(data, at, 4).ok_or("truncated DWARF record")? as usize;
        let end = at.checked_add(4 + length).filter(|&e| e <= data.len()).ok_or("DWARF record overruns its section")?;
        if next.peek().is_some_and(|&&(start, _)| (start as usize) < end) {
            return Err("DWARF record overlaps a contribution".into());
        }
        let record = &data[at..end];
        let empty = match section.name {
            b".debug_info" => {
                any = true;
                retired_unit(record, abbrev)?
            }
            b".debug_frame" => {
                length == 0 || record.get(4..8) == Some(&[0xff; 4]) || record.get(16..24) == Some(&[0; 8])
            }
            // The padding before an emptied set's first tuple keeps its
            // bytes (LLVM writes 0xff); tuples align to the set or section.
            b".debug_aranges" => {
                let tuple = 2 * usize::from(record.get(10).copied().unwrap_or(0)).max(1);
                [keep.next_multiple_of(tuple), (at + keep).next_multiple_of(tuple) - at].iter().any(|&first| {
                    record.get(keep..first).is_some_and(|pad| pad.iter().all(|&b| b == 0 || b == 0xff))
                        && retired_ranges(&record[first..], tuple)
                })
            }
            _ => record.get(keep..).is_some_and(|rest| rest.iter().all(|&b| b == 0)),
        };
        if !empty {
            let name = String::from_utf8_lossy(section.name);
            return Err(format!("{name}+{at:#x}: a record outside every current contribution is not emptied").into());
        }
        at = end;
    }
    Ok(any)
}

/// An emptied set of ranges covers one byte at address zero with each tuple
/// before its terminator.
fn retired_ranges(tuples: &[u8], tuple: usize) -> bool {
    let (ranges, end) = tuples.split_at(tuples.len().saturating_sub(tuple));
    end.iter().all(|&b| b == 0)
        && ranges.chunks(tuple).all(|range| range.iter().enumerate().all(|(i, &b)| b == u8::from(i == tuple / 2)))
}

/// The abbreviation table of an emptied unit: compile units without
/// children, code 1 with one block for an attribute and code 2 with none.
const RETIRED: [u8; 14] = [1, 0x11, 0, 0x80, 0x40, 0x09, 0, 0, 2, 0x11, 0, 0, 0, 0];

/// An emptied unit keeps its length and version, names the table `RETIRED`
/// and holds one entry: a block of zeros up to the unit's end, or nothing
/// where only the entry's code fits.
fn retired_unit(unit: &[u8], abbrev: &[u8]) -> Result<bool, ReadError> {
    let version = read(unit, 4, 2).ok_or("truncated DWARF unit")?;
    let (table, entries) = match version {
        2..=4 => (6, 11),
        5 if matches!(unit.get(6), Some(1 | 3)) => (8, 12),
        _ => return Ok(false),
    };
    let Some(offset) = read(unit, table, 4).and_then(|o| usize::try_from(o).ok()) else { return Ok(false) };
    if !abbrev.get(offset..).is_some_and(|a| a.starts_with(&RETIRED)) {
        return Ok(false);
    }
    Ok(match unit.get(entries..) {
        Some([2]) => true,
        Some([1, block @ ..]) => {
            let digits = 1 + block.iter().take_while(|&&b| b & 0x80 != 0).count();
            digits <= 5
                && block.split_at_checked(digits).is_some_and(|(length, rest)| {
                    length.iter().rev().fold(0, |n, &b| n << 7 | usize::from(b & 0x7f)) == rest.len()
                        && rest.iter().all(|&b| b == 0)
                })
        }
        _ => false,
    })
}
