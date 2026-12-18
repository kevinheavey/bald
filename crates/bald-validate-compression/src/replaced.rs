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
use bald_validate_bindings::debug::is_debug;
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

/// More copies than this, the bytes say little (a range list is all
/// addresses and terminators): check such a part where a reference puts it.
const LISTED: usize = 64;

/// Every offset of `data` where `part`'s bytes stand, its fields aside, or
/// `None` past `limit` of them.
fn candidates(part: &Part<'_>, data: &[u8], limit: usize) -> Result<Option<Vec<u64>>, ReadError> {
    let runs = plain(part)?;
    let source = part.source.data;
    let align = part.source.align.max(1);
    let &(a, b) = runs.iter().max_by_key(|(a, b)| b - a).ok_or("empty DWARF contribution")?;
    let mut found = Vec::new();
    let mut from = 0;
    // Overlapping occurrences too: a run of zeros recurs at every byte.
    let finder = memchr::memmem::Finder::new(&source[a..b]);
    while let Some(at) = data.get(from..).and_then(|rest| finder.find(rest)).map(|at| from + at) {
        if let Some(base) = at.checked_sub(a).map(|base| base as u64)
            && base.is_multiple_of(align)
            && stands(part, &runs, data, base)
        {
            if found.len() == limit {
                return Ok(None);
            }
            found.push(base);
        }
        from = at + 1;
    }
    Ok(Some(found))
}

/// Whether `part`'s bytes outside its fields (`runs`) stand at `base`.
fn stands(part: &Part<'_>, runs: &[(usize, usize)], data: &[u8], base: u64) -> bool {
    let source = part.source.data;
    usize::try_from(base).ok().is_some_and(|base| {
        base.checked_add(source.len()).is_some_and(|end| end <= data.len())
            && runs.iter().all(|&(a, b)| data[base + a..base + b] == source[a..b])
    })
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

/// The value of field `r` of a part placed at `base` in `data`.
fn field(data: &[u8], base: u64, r: &bald_validate_elf::Rela) -> Option<u64> {
    read(data, usize::try_from(base.checked_add(r.offset)?).ok()?, width(r.kind).ok()?)
}

/// The NUL-terminated string at `at`, without its terminator.
fn string(data: &[u8], at: u64) -> Option<&[u8]> {
    let tail = data.get(usize::try_from(at).ok()?..)?;
    tail.iter().position(|&b| b == 0).map(|end| &tail[..end])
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
    let mut parts = BTreeMap::<Id, (usize, &Part<'_>)>::new();
    let mut runs = BTreeMap::<Id, Vec<(usize, usize)>>::new();
    for (output, list) in &deferred {
        for part in list {
            parts.insert(part.id, (*output, part));
            runs.insert(part.id, plain(part)?);
        }
    }
    // Bytes alone cannot tell apart units that name their strings by index,
    // or tables two objects share: a copy stands only where its fields into
    // string sections name the input's strings, and (below) where its other
    // fields land on copies of their own targets.
    let matches = |id: Id, base: u64| {
        let (output, part) = parts[&id];
        let obj = &objects[id.0];
        base.is_multiple_of(part.source.align.max(1))
            && stands(part, &runs[&id], sections[output].data, base)
            && part.fields.iter().all(|r| {
                let Some(sym) = obj.symbols.get(r.symbol) else { return false };
                let Some(input) = obj.sections.get(sym.section).filter(|t| t.flags & 0x12 == 0x10 && is_debug(t))
                else {
                    return true;
                };
                let strings = sections.iter().find(|s| s.name == input.name).map_or(&[][..], |s| s.data);
                let want = string(input.data, sym.value.wrapping_add_signed(r.addend));
                want.is_some() && field(sections[output].data, base, r).and_then(|v| string(strings, v)) == want
            })
    };
    let mut found = BTreeMap::<Id, Vec<u64>>::new();
    for (&id, &(output, part)) in &parts {
        if let Some(listed) = candidates(part, sections[output].data, LISTED)? {
            found.insert(id, listed.into_iter().filter(|&base| matches(id, base)).collect());
        }
    }
    let mut dependents = BTreeMap::<Id, Vec<Id>>::new();
    for (&id, &(_, part)) in &parts {
        for r in &part.fields {
            let target = (id.0, objects[id.0].symbols.get(r.symbol).ok_or("invalid DWARF symbol")?.section);
            if target != id && parts.contains_key(&target) {
                dependents.entry(target).or_default().push(id);
            }
        }
    }
    let mut work: Vec<Id> = found.keys().copied().collect();
    while let Some(id) = work.pop() {
        let (output, part) = parts[&id];
        let supported = |base: u64| {
            part.fields.iter().all(|r| {
                let Some(sym) = objects[id.0].symbols.get(r.symbol) else { return false };
                let target = (id.0, sym.section);
                let implied = field(sections[output].data, base, r)
                    .map(|v| v.wrapping_sub(sym.value.wrapping_add_signed(r.addend)));
                match (found.get(&target), pending.offsets.get(&target)) {
                    _ if target == id => implied == Some(base),
                    (Some(copies), _) => implied.is_some_and(|b| copies.binary_search(&b).is_ok()),
                    (None, Some(&start)) => implied == Some(start),
                    (None, None) if parts.contains_key(&target) => implied.is_some_and(|b| matches(target, b)),
                    (None, None) => true,
                }
            })
        };
        let kept: Vec<u64> = found[&id].iter().copied().filter(|&base| supported(base)).collect();
        if kept.len() != found[&id].len() {
            found.insert(id, kept);
            work.extend(dependents.get(&id).into_iter().flatten());
        }
    }
    // A unit's field into another contribution places it exactly: until a
    // part's referrers stand, neither a unique match nor a guess places it.
    // Address-range and name sets refer back to units, not onward.
    let mut referrers = BTreeMap::<Id, Vec<Id>>::new();
    for (&id, &(output, part)) in &parts {
        if !matches!(sections[output].name, b".debug_aranges" | b".debug_pubnames" | b".debug_pubtypes")
            && !sections[output].name.starts_with(b".debug_gnu_pub")
        {
            for r in &part.fields {
                let target = (id.0, objects[id.0].symbols.get(r.symbol).ok_or("invalid DWARF symbol")?.section);
                if target != id && parts.contains_key(&target) {
                    referrers.entry(target).or_default().push(id);
                }
            }
        }
    }
    let mut state = State { placed: BTreeMap::new(), taken: BTreeMap::new(), rows: Vec::new() };
    let mut queue = pending.rows.clone();
    loop {
        let mut progress = false;
        while let Some((file, r, actual)) = queue.pop() {
            let sym = objects[file].symbols.get(r.symbol).ok_or("invalid DWARF symbol")?;
            let target = (file, sym.section);
            if !parts.contains_key(&target) || state.placed.contains_key(&target) {
                continue;
            }
            let base = actual.wrapping_sub(sym.value.wrapping_add_signed(r.addend));
            let listed = found.get(&target).map(|copies| copies.contains(&base));
            if !listed.unwrap_or_else(|| matches(target, base)) {
                return Err("DWARF reference to an unmatched contribution".into());
            }
            queue.extend(state.place(target, base, parts[&target], sections)?);
            progress = true;
        }
        let ready = |id: &Id, placed: &BTreeMap<Id, u64>| {
            !placed.contains_key(id) && referrers.get(id).is_none_or(|r| r.iter().all(|q| placed.contains_key(q)))
        };
        for (&id, choices) in &found {
            if ready(&id, &state.placed) && choices.len() == 1 {
                queue.extend(state.place(id, choices[0], parts[&id], sections)?);
                progress = true;
            }
        }
        if progress {
            continue;
        }
        // Unreferenced and repeated: a copy whose fields into placed debug
        // contributions agree, and of those the latest, the appended one.
        let mut unplaced = parts.keys().filter(|id| !state.placed.contains_key(id)).peekable();
        let Some(&&first) = unplaced.peek() else { break };
        let id = unplaced.find(|id| ready(id, &state.placed)).copied().unwrap_or(first);
        let (output, part) = parts[&id];
        let choices = match found.get(&id) {
            Some(listed) => listed.clone(),
            None => candidates(part, sections[output].data, usize::MAX)?.unwrap_or_default(),
        };
        let free = |base: u64| {
            let end = base + part.source.size;
            state.taken.get(&output).is_none_or(|r| r.iter().all(|&(a, b)| end <= a || b <= base))
        };
        let agrees = |base: u64| {
            part.fields.iter().all(|r| {
                let Some(sym) = objects[id.0].symbols.get(r.symbol) else { return false };
                let target = (id.0, sym.section);
                let Some(&start) = state.placed.get(&target).or_else(|| pending.offsets.get(&target)) else {
                    return true;
                };
                field(sections[output].data, base, r)
                    == Some(start.wrapping_add(sym.value).wrapping_add_signed(r.addend))
            })
        };
        let base = choices.iter().rev().copied().find(|&base| free(base) && agrees(base) && matches(id, base));
        let base = base.ok_or("missing DWARF contribution")?;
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
            // The padding before an emptied set's first tuple keeps its
            // bytes (LLVM writes 0xff); tuples align to the set or section.
            b".debug_aranges" => {
                let tuple = 2 * usize::from(record.get(10).copied().unwrap_or(0)).max(1);
                [keep.next_multiple_of(tuple), (at + keep).next_multiple_of(tuple) - at].iter().any(|&first| {
                    record.get(keep..first).is_some_and(|pad| pad.iter().all(|&b| b == 0 || b == 0xff))
                        && record[first..].iter().all(|&b| b == 0)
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
