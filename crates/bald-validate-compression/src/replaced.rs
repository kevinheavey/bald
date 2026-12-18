//! The debug sections of a re-placing incremental link. Each edited object's
//! contributions are appended, and its old compile units, address-range
//! sets, frame descriptions and name sets are emptied where they stand, so
//! that a debugger finds one description of each function. Older bytes stay
//! in the other debug sections, which only the emptied units referred to.
//!
//! Without the previous image this checks what a debugger reads: every
//! current contribution stands somewhere whole, its fields relocated; every
//! unit and record outside one is emptied; and no index names an old unit.
use crate::Part;
use crate::fields::Pending;
use bald_validate_elf::{Elf, ReadError, Section};
use std::collections::BTreeMap;

type Id = (usize, usize);

pub(crate) fn width(kind: u32) -> Result<usize, ReadError> {
    match kind {
        1 | 17 => Ok(8),
        10 | 21 => Ok(4),
        _ => Err(ReadError::Unsupported("DWARF relocation kind".into())),
    }
}

/// The byte ranges of `part` outside its relocated fields.
fn plain(part: &Part<'_>) -> Result<Vec<(usize, usize)>, ReadError> {
    let mut runs = Vec::with_capacity(part.fields.len() + 1);
    let mut start = 0;
    for r in &part.fields {
        let at = usize::try_from(r.offset).map_err(|_| "DWARF offset overflow")?;
        if at < start || at + width(r.kind)? > part.source.data.len() {
            return Err("invalid DWARF field".into());
        }
        runs.push((start, at));
        start = at + width(r.kind)?;
    }
    runs.push((start, part.source.data.len()));
    Ok(runs)
}

/// Every offset of `data` where `part` stands, its fields aside.
fn candidates(part: &Part<'_>, data: &[u8]) -> Result<Vec<u64>, ReadError> {
    let runs = plain(part)?;
    let source = part.source.data;
    let len = source.len();
    let fits = |base: usize| {
        base.checked_add(len).is_some_and(|end| end <= data.len())
            && runs.iter().all(|&(a, b)| data[base + a..base + b] == source[a..b])
    };
    let align = usize::try_from(part.source.align.max(1)).map_err(|_| "DWARF alignment overflow")?;
    let &(a, b) = runs.iter().max_by_key(|(a, b)| b - a).ok_or("empty DWARF contribution")?;
    let found: Vec<usize> = if b - a >= 4 {
        memchr::memmem::find_iter(data, &source[a..b]).filter_map(|at| at.checked_sub(a)).collect()
    } else {
        (0..=data.len().saturating_sub(len)).step_by(align).collect()
    };
    Ok(found.into_iter().filter(|&base| base % align == 0 && fits(base)).map(|base| base as u64).collect())
}

struct State {
    placed: BTreeMap<Id, u64>,
    /// Spans each output section's placed parts cover.
    taken: BTreeMap<usize, Vec<(u64, u64)>>,
    rows: Vec<(usize, bald_validate_elf::Rela, u64)>,
}

impl State {
    /// Place `part` at `base` in `output`; its fields, to follow.
    fn place(
        &mut self,
        id: Id,
        base: u64,
        (output, part): (usize, &Part<'_>),
        sections: &[Section<'_>],
    ) -> Result<Vec<(usize, bald_validate_elf::Rela, u64)>, ReadError> {
        let end = base + part.source.size;
        let ranges = self.taken.entry(output).or_default();
        if ranges.iter().any(|&(a, b)| a < end && base < b) {
            return Err("overlapping DWARF contributions".into());
        }
        ranges.push((base, end));
        self.placed.insert(id, base);
        let data = sections[output].data;
        let mut fields = Vec::with_capacity(part.fields.len());
        for &r in &part.fields {
            let at = usize::try_from(base + r.offset).map_err(|_| "DWARF offset overflow")?;
            fields.push((id.0, r, read(data, at, width(r.kind)?).ok_or("invalid DWARF field")?));
        }
        self.rows.extend_from_slice(&fields);
        Ok(fields)
    }
}

fn read(data: &[u8], at: usize, width: usize) -> Option<u64> {
    let mut bytes = [0; 8];
    bytes[..width].copy_from_slice(data.get(at..at.checked_add(width)?)?);
    Some(u64::from_le_bytes(bytes))
}

/// Place each part of the `deferred` output sections, which their cold layout
/// does not explain, and check what lies outside them. `pending` holds the
/// sections that did match their cold layout.
pub(crate) fn locate(
    objects: &[Elf<'_>],
    sections: &[Section<'_>],
    deferred: Vec<(usize, Vec<Part<'_>>)>,
    pending: &mut Pending,
) -> Result<(), ReadError> {
    let mut found = BTreeMap::<Id, Vec<u64>>::new();
    let mut parts = BTreeMap::<Id, (usize, &Part<'_>)>::new();
    for (output, list) in &deferred {
        for part in list {
            found.insert(part.id, candidates(part, sections[*output].data)?);
            parts.insert(part.id, (*output, part));
        }
    }
    // A field into a debug section names where its target contribution
    // starts. Follow those from every placed part until nothing changes.
    let mut state = State { placed: BTreeMap::new(), taken: BTreeMap::new(), rows: Vec::new() };
    let mut queue = pending.rows.clone();
    loop {
        let mut progress = false;
        while let Some((file, r, actual)) = queue.pop() {
            let sym = objects[file].symbols.get(r.symbol).ok_or("invalid DWARF symbol")?;
            let target = (file, sym.section);
            let Some(choices) = found.get(&target).filter(|_| !state.placed.contains_key(&target)) else { continue };
            let base = actual.wrapping_sub(sym.value.wrapping_add_signed(r.addend));
            if !choices.contains(&base) {
                return Err("DWARF reference to an unmatched contribution".into());
            }
            queue.extend(state.place(target, base, parts[&target], sections)?);
            progress = true;
        }
        for (&id, choices) in &found {
            if !state.placed.contains_key(&id) && choices.len() == 1 {
                queue.extend(state.place(id, choices[0], parts[&id], sections)?);
                progress = true;
            }
        }
        if progress {
            continue;
        }
        // Unreferenced and repeated: the latest copy is the appended one.
        let Some((&id, choices)) = found.iter().find(|(id, _)| !state.placed.contains_key(id)) else { break };
        let (output, part) = parts[&id];
        let free = |base: u64| {
            let end = base + part.source.size;
            state.taken.get(&output).is_none_or(|r| r.iter().all(|&(a, b)| end <= a || b <= base))
        };
        let base = choices.iter().rev().copied().find(|&base| free(base)).ok_or("missing DWARF contribution")?;
        queue.extend(state.place(id, base, parts[&id], sections)?);
    }
    pending.rows.append(&mut state.rows);
    pending.offsets.extend(&state.placed);
    let mut taken = state.taken;
    let mut retired = false;
    for (output, _) in &deferred {
        let section = &sections[*output];
        let mut spans = taken.remove(output).unwrap_or_default();
        spans.sort_unstable();
        retired |= emptied(section, &spans, sections)?;
    }
    if retired && sections.iter().any(|s| matches!(s.name, b".debug_names" | b".gdb_index")) {
        return Err("a debug index names emptied units".into());
    }
    Ok(())
}

/// Check what `section` holds outside the contributions at `spans`: emptied
/// units and records, or older bytes nothing reaches. Whether it has any
/// emptied unit.
fn emptied(section: &Section<'_>, spans: &[(u64, u64)], sections: &[Section<'_>]) -> Result<bool, ReadError> {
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

/// An emptied unit keeps its length and version, names a one-entry
/// abbreviation table (a compile unit with no attributes and no children)
/// and holds that one entry, then zeros.
fn retired_unit(unit: &[u8], abbrev: &[u8]) -> Result<bool, ReadError> {
    let version = read(unit, 4, 2).ok_or("truncated DWARF unit")?;
    let (table, entries) = match version {
        2..=4 => (6, 11),
        5 if matches!(unit.get(6), Some(1 | 3)) => (8, 12),
        _ => return Ok(false),
    };
    let Some(offset) = read(unit, table, 4).and_then(|o| usize::try_from(o).ok()) else { return Ok(false) };
    let stub = abbrev.get(offset..).and_then(|a| a.get(..6)) == Some(&[1, 0x11, 0, 0, 0, 0]);
    Ok(stub && unit.get(entries) == Some(&1) && unit.get(entries + 1..).is_some_and(|r| r.iter().all(|&b| b == 0)))
}
