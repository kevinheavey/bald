//! Debug information for a re-placing patch: the replaced inputs' compile
//! units give way to the placed inputs', appended in each debug section's
//! room and relocated against where their functions and data now are.
use crate::{Placing, Resolver};
use bald_wasm_replace_image::Image;
use bald_wasm_replace_state::{Custom, State};
use hashbrown::{HashMap, HashSet};

/// Each placed input's debug contributions, and the debug sections the
/// image lacked, made: (name, contents).
pub(crate) type Debugged = (Vec<Vec<Custom>>, Vec<(String, Vec<u8>)>);

/// A debug section: where its contents start and end, and the room after it.
struct Debug {
    start: usize,
    contents: usize,
    end: usize,
    room: (usize, usize),
    tail: Vec<u8>,
}

/// Blank the replaced inputs' `.debug_info` units and append the placed
/// inputs' debug contributions. Returns each placed input's contributions.
#[expect(clippy::too_many_arguments, reason = "the patch's parts, each its own")]
pub(crate) fn plan(
    image: &Image<'_>,
    bytes: &[u8],
    state: &State,
    replaced: &HashSet<&str>,
    placings: &[Placing<'_>],
    resolver: &mut Resolver<'_, '_>,
    offset: &dyn Fn(u32) -> Option<(u64, u64)>,
    mut writes: bald_wasm_replace_old::features::DebugWrites<'_>,
) -> Result<Debugged, String> {
    let mut sections: HashMap<String, Debug> = HashMap::new();
    for (i, &s) in image.sections.iter().enumerate() {
        let Some((name, contents)) = bald_wasm_room::custom_name(bytes, s).filter(|_| s.id == 0) else { continue };
        let Some(name) = std::str::from_utf8(name).ok().filter(|n| n.starts_with(".debug_")) else { continue };
        let room = image.is_room(i + 1).then(|| image.sections[i + 1]).map(|r| (r.start, r.end));
        let room = room.filter(|_| s.payload - s.start == 6).ok_or_else(|| format!("{name} has no room after it"))?;
        sections.insert(name.to_owned(), Debug { start: s.start, contents, end: s.end, room, tail: Vec::new() });
    }
    // The replaced inputs' address tables and line programs stop naming code.
    let stale = state.objects.iter().filter(|o| replaced.contains(o.name.as_str())).flat_map(|o| &o.customs);
    let stale = stale.map(|c| (c.section.as_str(), c.offset, c.len));
    writes.extend(bald_wasm_replace_retire::writes(bytes, stale, |name| sections.get(name).map(|s| s.contents))?);
    let wants_debug = placings.iter().any(|p| p.object.custom.iter().any(|c| c.name.starts_with(".debug_")));
    if sections.is_empty() && !wants_debug {
        return Ok((vec![Vec::new(); placings.len()], Vec::new()));
    }
    // Debug sections the image lacks are made at its end.
    let mut fresh: Vec<String> = Vec::new();
    for placing in placings {
        for custom in placing.object.custom.iter().filter(|c| c.name.starts_with(".debug_")) {
            if !sections.contains_key(custom.name.as_str()) && !fresh.contains(&custom.name) {
                fresh.push(custom.name.clone());
            }
        }
    }
    for name in &fresh {
        sections.insert(name.clone(), Debug { start: 0, contents: 0, end: 0, room: (0, 0), tail: Vec::new() });
    }
    // The filler units' abbreviation, once per patch.
    let abbrev = sections.get_mut(".debug_abbrev").ok_or("no .debug_abbrev")?;
    let filler_abbrev = u32::try_from(abbrev.end - abbrev.contents).map_err(|_| "a debug section is too large")?;
    abbrev.tail.extend(bald_wasm_replace_debug::filler::ABBREV);
    // New units go where replaced ones were if they fit, else last.
    let mut holes = bald_wasm_replace_debug::filler::Holes::default();
    if let Some(info) = sections.get(".debug_info") {
        for object in state.objects.iter().filter(|o| replaced.contains(o.name.as_str())) {
            for c in object.customs.iter().filter(|c| c.section == ".debug_info") {
                let at = info.contents + usize::try_from(c.offset).map_err(|_| "a unit is out of range")?;
                let len = usize::try_from(c.len).map_err(|_| "a unit is out of range")?;
                holes.add(&bytes[..info.end], at, len).map_err(|_| "a unit is out of range")?;
            }
        }
    }
    // Strings the replaced inputs used are referred to where they are.
    const STR: &str = ".debug_str";
    let mut ranges: Vec<(u64, u64)> = (state.objects.iter())
        .filter(|o| replaced.contains(o.name.as_str()))
        .flat_map(|o| o.customs.iter().filter(|c| c.section == STR).map(|c| (c.offset, c.len)))
        .collect();
    ranges.sort_unstable();
    ranges.dedup();
    let mut strings = sections
        .get(STR)
        .map(|s| bald_wasm_replace_debug::strings::Strings::new(&bytes[s.contents..s.end], ranges.iter().copied()));
    let mut out = Vec::with_capacity(placings.len());
    for (oi, placing) in placings.iter().enumerate() {
        let object = &placing.object;
        // A pulled input's records stay; the fields naming what it now places are set.
        if let Some(record) = placing.pulled.as_ref().and_then(|p| p.record).map(|o| &state.objects[o]) {
            let body = |ci: usize| placing.bodies.get(ci).copied().flatten().and_then(|b| offset(b.index().0));
            let contents = |name: &str| sections.get(name).map(|s| s.contents);
            let value = |r: &_| resolver.value(oi, placing, r).ok();
            let fields = bald_wasm_replace_check::pulled_debug(object, record, &placing.want, contents, body, value);
            writes.extend(fields?);
            out.push(Vec::new());
            continue;
        }
        // Where each contribution goes: after what the section holds and
        // what this patch appended before it.
        let mut bases: HashMap<usize, u64> = HashMap::new();
        let mut records = Vec::new();
        for custom in object.custom.iter().filter(|c| c.name.starts_with(".debug_") && c.name != STR) {
            let section = sections.get_mut(custom.name.as_str()).ok_or("a debug section went")?;
            let len = custom.chunk.bytes.len();
            let hole = (custom.name == ".debug_info").then(|| holes.take(len)).flatten();
            let base = hole.unwrap_or(section.end + section.tail.len()) - section.contents;
            bases.insert(custom.section, base as u64);
            if hole.is_none() {
                section.tail.resize(section.tail.len() + len, 0);
            }
            records.push(Custom { section: custom.name.clone(), offset: base as u64, len: len as u64 });
        }
        for custom in object.custom.iter().filter(|c| c.name.starts_with(".debug_") && c.name != STR) {
            let mut contents = custom.chunk.bytes.to_vec();
            let tombstone = bald_wasm_patch::tombstone(&custom.name).value(0);
            for r in object.relocs(&custom.chunk).iter() {
                let symbol = object.symbols.get(r.index()).ok_or("a debug relocation names no symbol")?;
                let value = match r.kind {
                    8 => {
                        let ci = (symbol.index as usize).checked_sub(object.imports.len());
                        let body =
                            ci.and_then(|ci| placing.bodies.get(ci).copied().flatten()).filter(|_| !symbol.undefined());
                        match body.and_then(|b| offset(b.index().0)) {
                            Some(at) => {
                                let len = object.code[(symbol.index as usize) - object.imports.len()].bytes.len();
                                bald_wasm_replace_check::covered(&mut contents, &custom.name, &r, (len, at))
                            }
                            None => tombstone,
                        }
                    }
                    9 => match object.custom_at(symbol.index as usize).filter(|&at| object.custom[at].name == STR) {
                        Some(pool) => {
                            let at = usize::try_from(r.addend).map_err(|_| "a debug string is out of range")?;
                            let strings = strings.as_mut().ok_or("no .debug_str")?;
                            strings.place(object.custom[pool].chunk.bytes, at).ok_or("a debug string does not end")?
                        }
                        None => {
                            let base = bases.get(&(symbol.index as usize)).copied();
                            base.map_or(tombstone, |b| b.wrapping_add_signed(r.addend))
                        }
                    },
                    _ => resolver.value(oi, placing, &r).unwrap_or(tombstone),
                };
                let field =
                    contents.get_mut(r.offset..r.offset + r.width()).ok_or("a debug relocation lies outside")?;
                r.write_value(field, value & 0xffff_ffff).map_err(|e| e.to_string())?;
            }
            let section = sections.get_mut(custom.name.as_str()).ok_or("a debug section went")?;
            let base = usize::try_from(bases[&custom.section]).map_err(|_| "a debug section is too large")?;
            match base.checked_sub(section.end - section.contents) {
                Some(at) => section.tail[at..at + contents.len()].copy_from_slice(&contents),
                None => writes.push(((section.contents + base) as u64, contents)),
            }
        }
        out.push(records);
    }
    writes.extend(holes.blanks(filler_abbrev).ok_or("a unit is too short to blank")?);
    // Each placed input's strings are among the ones this patch drew on.
    if let Some(strings) = strings {
        let (start, tail) = strings.finish();
        if !tail.is_empty() {
            ranges.push((start, tail.len() as u64));
            sections.get_mut(STR).ok_or("no .debug_str")?.tail = tail;
        }
    }
    for (records, placing) in out.iter_mut().zip(placings) {
        let kept = placing.pulled.as_ref().is_some_and(|p| p.record.is_some());
        if !kept && placing.object.custom.iter().any(|c| c.name == STR) {
            records.extend(ranges.iter().map(|&(offset, len)| Custom { section: STR.into(), offset, len }));
        }
    }
    let made: Vec<(String, Vec<u8>)> =
        fresh.into_iter().filter_map(|name| Some((name.clone(), sections.remove(&name)?.tail))).collect();
    for (name, section) in sections.iter_mut().filter(|(_, s)| !s.tail.is_empty()) {
        let (room, more) = (section.room.1 - section.room.0, section.tail.len());
        let size = u32::try_from(section.end - section.start - 6 + more).map_err(|_| "too large")?;
        writes.push((section.start as u64 + 1, bald_wasm_room::padded(size).to_vec()));
        let tail = bald_wasm_room::close(std::mem::take(&mut section.tail), room);
        writes.push((
            section.end as u64,
            tail.ok_or_else(|| format!("{name}'s room is used up ({more} bytes more, {room} free)"))?,
        ));
    }
    Ok((out, made))
}
