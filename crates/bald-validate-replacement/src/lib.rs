//! Check GNU packed re-placement from the current objects and image.
//!
//! The ordinary layout gives disjoint candidate slots. A whole, live,
//! read-only contribution in a patch load identifies a file whose cold
//! slots may be reused. For a code-only structural edit, a checked pair
//! of input sets identifies the owner. No cache claims or linker IDs are used.
//! Check every consumed byte or field again at the recovered placement.
#![forbid(unsafe_code)]
mod anchor;
use bald_validate_slots::{self as retired, output};
pub mod text;

use bald_validate_elf::ReadError::{Malformed, Unsupported};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use bald_validate_merge::{Pool, is_merge};
use bald_validate_placement::{Location, Locations};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);

fn read(s: Section<'_>, addr: u64, size: u64) -> Result<&[u8], ReadError> {
    let at = addr.checked_sub(s.addr).ok_or("placement before section")?;
    let end = at.checked_add(size).ok_or("overflowing placement")?;
    s.data.get(at as usize..end as usize).ok_or_else(|| "placement outside section".into())
}

fn table(s: Section<'_>) -> bool {
    matches!(s.name, b".rodata" | b".gcc_except_table")
}

// Switch tables can share a section with ordinary constant bytes.
// Recover each PC32 word at its old address to check the unclaimed
// parts of a released slot. The live table is checked separately.
fn switch_words(id: Id, obj: &Elf<'_>, base: u64, locations: &Locations) -> Option<Vec<u8>> {
    let section = obj.sections[id.1];
    if section.name != b".rodata"
        || section.kind != 1
        || section.flags != 2
        || section.size != section.data.len() as u64
        || section.data.is_empty()
    {
        return None;
    }
    let mut bytes = Vec::new();
    let mut code = None;
    for r in obj.relas.iter().filter(|r| r.section == id.1) {
        let sym = obj.symbols.get(r.symbol)?;
        let text = obj.sections.get(sym.section)?;
        let loc = locations.get(&(id.0, sym.section))?;
        // The addend includes the offset *within* the table, which
        // can start after other constants. A - r.offset may be negative.
        let adjusted = i128::from(r.addend) - i128::from(r.offset);
        if r.kind != 2
            || !r.offset.is_multiple_of(4)
            || r.offset < bytes.len() as u64
            || sym.bind != 0
            || sym.kind != 3
            || sym.value != 0
            || text.flags != 6
            || r.addend < 0
            || adjusted >= i128::from(text.size)
            || code.replace(sym.section).is_some_and(|earlier| earlier != sym.section)
        {
            return None;
        }
        let disp = i32::try_from(i128::from(loc.address) + adjusted - i128::from(base)).ok()?;
        let at = usize::try_from(r.offset).ok()?;
        bytes.extend_from_slice(section.data.get(bytes.len()..at)?);
        if section.data.get(at..at.checked_add(4)?)? != [0; 4] {
            return None;
        }
        bytes.extend_from_slice(&disp.to_le_bytes());
    }
    code?;
    bytes.extend_from_slice(section.data.get(bytes.len()..)?);
    Some(bytes)
}

// This selection is only a proposal. Each proposed extension contribution
// must also have an independent anchor and satisfy every live use.
fn extension(
    objects: &[Elf<'_>],
    dead: &BTreeSet<Id>,
    image: &Elf<'_>,
    out: Section<'_>,
    locations: &Locations,
    previous: &mut retired::Inputs<'_>,
) -> Result<BTreeMap<Id, u64>, ReadError> {
    let mut proposals = BTreeMap::new();
    let mut known = BTreeSet::new();
    let mut current = 0usize;
    while current < out.data.len() {
        let address = out.addr + current as u64;
        if let Some(len) = previous.inactive(objects, address, &out.data[current..])? {
            current += len;
            continue;
        }
        let aligned =
            |s: &Section<'_>| address.checked_next_multiple_of(s.align.max(1)).filter(|&v| v - out.addr < out.size);
        let mut candidates = Vec::new();
        let mut best = (0, false);
        for (f, obj) in objects.iter().enumerate() {
            for (i, s) in obj.sections.iter().enumerate() {
                if s.data.is_empty()
                    || s.data.len() < best.0
                    || s.flags & 7 != 2
                    || !s.name.starts_with(b".rodata")
                    || !aligned(s).is_some_and(|a| out.data[(a - out.addr) as usize..].starts_with(s.data))
                    || dead.contains(&(f, i))
                    || !(is_merge(s) || locations.contains_key(&(f, i)))
                {
                    continue;
                }
                // Shared constants can occur in many files. Prefer an
                // object already identified by a unique contribution.
                let rank = (s.data.len(), known.contains(&f));
                if rank > best {
                    candidates.clear();
                    best = rank;
                }
                if rank == best {
                    candidates.push((f, i));
                }
            }
        }
        // A stale constant can start with an unrelated, shorter payload.
        // Do not consume that prefix on its bytes alone. Treat a local
        // reference from the old layout as a hint only. update() checks all
        // anchors again after recovering final code addresses.
        let anchored = |&(f, i): &Id| {
            let obj = &objects[f];
            obj.relas.iter().any(|r| {
                let Some(sym) = obj.symbols.get(r.symbol) else { return false };
                sym.bind == 0
                    && sym.section == i
                    && matches!(field_anchor(f, r, sym.value, image, locations), Ok(Some(base)) if Some(base) == aligned(&obj.sections[i]))
            })
        };
        let unique = (candidates.len() == 1).then(|| candidates[0]);
        candidates.retain(anchored);
        if candidates.is_empty() {
            // A switch table has no stable payload bytes. An ordinary
            // read-only constant may also have stale bytes. In either
            // case require a unique local reference below, then check
            // the entire contribution at its final location.
            for &id @ (file, section) in locations.keys() {
                let obj = objects.get(file).ok_or("invalid ordinary input")?;
                let s = obj.sections.get(section).ok_or("invalid ordinary section")?;
                if s.size <= out.size - current as u64
                    && !dead.contains(&id)
                    && (switch_words(id, obj, address, locations).is_some()
                        || s.name.starts_with(b".rodata.")
                            && s.kind == 1
                            && s.flags == 2
                            && !s.data.is_empty()
                            && s.size == s.data.len() as u64
                            && !obj.relas.iter().any(|r| r.section == section))
                {
                    candidates.push(id);
                }
            }
            for &id @ (file, section) in previous.atoms.keys() {
                let s = objects.get(file).and_then(|o| o.sections.get(section)).ok_or("invalid retired input")?;
                if is_merge(s)
                    && !dead.contains(&id)
                    && s.size > 0
                    && s.data.len() as u64 == s.size
                    && s.size <= out.size - current as u64
                {
                    candidates.push(id);
                }
            }
            candidates.retain(anchored);
            // A moved LSDA may contain relocated typeinfo pointers.
            // Only a file with independently identified code growth can
            // explain a new LSDA this way. A matching size in unchanged CRT
            // code cannot justify missing history. Check final FDEs below.
            if candidates.is_empty() && unique.is_none() {
                for &id @ (file, section) in locations.keys() {
                    let s = objects[file].sections[section];
                    if s.name.starts_with(b".gcc_except_table")
                        && previous.prior.text.keys().any(|&(f, _)| f == file)
                        && (s.flags, s.kind) == (2, 1)
                        && !s.data.is_empty()
                        && s.size == s.data.len() as u64
                        && s.size <= out.size - current as u64
                        && !dead.contains(&id)
                        && !proposals.contains_key(&id)
                    {
                        candidates.push(id);
                    }
                }
            }
            // Preserve a unique payload proposal when its reference was
            // damaged or its containing code moved. It still needs proof.
            if candidates.is_empty()
                && let Some(id) = unique
            {
                candidates.push(id);
            }
        }
        let [id] = candidates.as_slice() else {
            return Err(Unsupported(format!("no unique read-only extension contribution at {current:#x}")));
        };
        let input = &objects[id.0].sections[id.1];
        // An alignment gap belongs to the following contribution. Do
        // not skip arbitrary zero runs, even inside a checked extension.
        let start = aligned(input).ok_or("extension alignment overflow")?;
        let offset = (start - out.addr) as usize;
        if out.data[current..offset].iter().any(|&b| b != 0) {
            return Err("nonzero read-only extension padding".into());
        }
        if proposals.insert(*id, start).is_some() {
            return Err("duplicate read-only extension contribution".into());
        }
        known.insert(id.0);
        current = offset.checked_add(input.data.len()).filter(|&v| v <= out.data.len()).ok_or("short extension")?;
    }
    // Static CRT code can grow without any change to the read-only pool.
    // A later edit can return it to the cold slot, leaving just traps.
    let packed_text = previous.packed_crt() && (!previous.prior.text.is_empty() || previous.prior_text().is_some());
    if proposals.is_empty()
        && (previous.released.is_empty() && previous.prior.data.is_none() && !packed_text || out.size != 0)
    {
        return Err(Unsupported("hosted replacement needs a read-only extension".into()));
    }
    Ok(proposals)
}

// Use only anchored code and writable data to recover constant addresses.
// For a local symbol S at offset V, invert S+A(-P) then subtract V.
// A self-consistent field alone is insufficient: require an admissible
// slot, matching payload and agreement with every other placement hint.
fn field_anchor(
    f: usize,
    r: &Rela,
    value: u64,
    image: &Elf<'_>,
    locations: &Locations,
) -> Result<Option<u64>, ReadError> {
    let Some(loc) = locations.get(&(f, r.section)) else { return Ok(None) };
    let s = *image.sections.get(loc.output).ok_or("missing output for anchor")?;
    if !matches!(s.name, b".text" | b".bald.text" | b".data.rel.ro" | b".data") {
        return Ok(None);
    }
    let place = loc.address.checked_add(r.offset).ok_or("anchor address overflow")?;
    let field = match r.kind {
        1 => anchor::Field::Absolute(read(s, place, 8)?.try_into().unwrap()),
        2 => anchor::Field::Relative { place, bytes: read(s, place, 4)?.try_into().unwrap() },
        _ => return Ok(None),
    };
    let base = field.base(value, r.addend).ok_or("anchor outside address space")?;
    Ok(Some(base))
}

fn anchors(
    f: usize,
    obj: &Elf<'_>,
    image: &Elf<'_>,
    locations: &Locations,
    wanted: &BTreeSet<usize>,
) -> Result<BTreeMap<usize, u64>, ReadError> {
    let mut answers = bald_validate_frames::lsda_anchors(obj, image, |i| locations.get(&(f, i)).map(|l| l.address))
        .map_err(|why| match why {
            bald_validate_frames::Error::Unsupported(s) => Unsupported(s),
            bald_validate_frames::Error::Contradiction(s) => Malformed(s),
        })?;
    for r in &obj.relas {
        let sym = obj.symbols.get(r.symbol).ok_or("invalid anchor symbol")?;
        if sym.bind != 0 || !wanted.contains(&sym.section) {
            continue;
        }
        let Some(base) = field_anchor(f, r, sym.value, image, locations)? else { continue };
        if answers.insert(sym.section, base).is_some_and(|earlier| earlier != base) {
            return Err(
                format!("disagreeing read-only placement anchors for input {f}, section {}", sym.section).into()
            );
        }
    }
    Ok(answers)
}

struct Slot<'a> {
    original: Cow<'a, [u8]>,
    output: usize,
    limit: u64,
    used: BTreeMap<u64, u64>,
}

impl Slot<'_> {
    fn check(&self, start: u64, image: &Elf<'_>) -> Result<(), ReadError> {
        // Bald can reuse part of a slot without clearing the rest. The
        // unused suffix or alignment gap must still match the original
        // input bytes. No live reference is resolved via those bytes.
        let retired = |from: u64, to: u64| -> Result<(), ReadError> {
            let bytes = read(image.sections[self.output], from, to - from)?;
            if self.original.get((from - start) as usize..(to - start) as usize) != Some(bytes) {
                return Err(format!("unexplained retired read-only bytes at {from:#x}").into());
            }
            Ok(())
        };
        let mut cursor = start;
        for (&base, &end) in &self.used {
            if base < cursor {
                return Err("overlapping read-only copies".into());
            }
            retired(cursor, base)?;
            cursor = end;
        }
        retired(cursor, self.limit)
    }
}

pub fn update(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    dead: &BTreeSet<Id>,
    locations: &mut Locations,
    pool: &mut Pool,
    previous: &mut retired::Inputs<'_>,
) -> Result<text::Handoff, ReadError> {
    let (extra, ro) = output(image, b".bald.rodata")?;
    if ro.flags != 2 {
        return Err("writable read-only extension".into());
    }
    let (writable, data) = output(image, b".bald.data")?;
    if let Some((id, bytes)) = &previous.prior.data {
        let input = objects[id.0].sections[id.1];
        let old = locations.get_mut(id).ok_or("missing original data slot")?;
        let original = image.sections[old.output];
        if original.name != b".data" || read(original, old.address, bytes.len() as u64)? != bytes.as_ref() {
            return Err("changed retired data slot".into());
        }
        // Only a single whole contribution can occupy this extension.
        // All live references, symbols and bytes use the new location.
        if data.flags != 3 || data.size != input.size || !data.addr.is_multiple_of(input.align.max(1)) {
            return Err("wrong writable extension".into());
        }
        *old = Location { output: writable, address: data.addr };
    } else if data.size != 0 {
        return Err(Unsupported("writable extension needs a checked original data slot".into()));
    }
    let mut ext = extension(objects, dead, image, ro, locations, previous)?;
    let boundaries: BTreeSet<_> = ext.iter().map(|(&(f, i), &addr)| (f, addr + objects[f].sections[i].size)).collect();
    // A collected, code-only object has no read-only payload to anchor
    // its identity. A verified cold/current pair supplies its slots.
    let mut changed: BTreeSet<_> = ext.keys().map(|id| id.0).collect();
    if previous.packed_crt() {
        changed.extend(previous.prior.text.keys().map(|id| id.0));
    }
    for &file in previous.released.keys() {
        let obj = objects.get(file).ok_or("missing edited code object")?;
        if obj.sections.iter().enumerate().all(|(i, s)| {
            s.size == 0 || s.flags & 2 == 0 || s.flags & 4 != 0 || s.name == b".eh_frame" || dead.contains(&(file, i))
        }) {
            changed.insert(file);
        }
    }
    let changed: Vec<_> = changed.into_iter().collect();
    // Only the files with an identified extension release their old
    // read-only slots. The new, larger value can use another released
    // slot or the extension. Both require an independent anchor below.
    if previous.released.keys().any(|f| changed.binary_search(f).is_err()) {
        return Err(Unsupported("structural edit needs a re-placed object".into()));
    }
    for id in previous.grown.keys() {
        if !locations.contains_key(id) || changed.binary_search(&id.0).is_err() {
            return Err(Unsupported("growing read-only input needs a re-placed object".into()));
        }
    }
    if previous.prior.text.keys().any(|id| changed.binary_search(&id.0).is_err()) {
        // An older image can have no copy for the newly grown file.
        // A unique global main with the wrong size independently refutes
        // that image, without needing to infer a missing copy's location.
        let main_size = |obj: &Elf<'_>| {
            let mut rows =
                obj.symbols.iter().filter(|s| s.name == b"main" && (s.bind, s.kind) == (1, 2) && s.section != 0);
            let size = rows.next()?.size;
            rows.next().is_none().then_some(size)
        };
        if let Some((file, _)) = previous.main
            && let (Some(expected), Some(found)) = (main_size(&objects[file]), main_size(image))
            && expected != found
        {
            return Err(format!("wrong replacement main size: expected {expected}, found {found}").into());
        }
        return Err(Unsupported("changed code size without a replacement anchor".into()));
    }
    let handoff = text::update_text(objects, image, &changed, locations, previous)?;
    let mut copies = BTreeMap::new();
    for file in changed {
        let obj = &objects[file];
        let mut slots = BTreeMap::new();
        let mut wanted = BTreeSet::new();
        for (idx, s) in obj.sections.iter().enumerate() {
            let id = (file, idx);
            if s.size > 0 && is_merge(s) && !dead.contains(&id) {
                wanted.insert(idx);
            } else if let Some(old) = locations.get(&id)
                && table(*image.sections.get(old.output).ok_or("missing ordinary output")?)
            {
                wanted.insert(idx);
                if s.size == 0 {
                    continue;
                }
                let size = previous.grown.get(&id).map_or(s.size, |old| old.len() as u64);
                let limit = old.address.checked_add(size).ok_or("slot overflow")?;
                // A code edit can change both a table's target and its
                // addends. Never replace verified cold words with values
                // reconstructed from the current input.
                let out = image.sections[old.output];
                let original = if let Some((addr, data)) = previous.original(out.name) {
                    let bytes = read(Section { addr, data, ..out }, old.address, size)?;
                    if previous.grown.get(&id).is_some_and(|&old| old != bytes) {
                        return Err(Unsupported("missing prior read-only copy".into()));
                    }
                    Cow::Borrowed(bytes)
                } else {
                    switch_words(id, obj, old.address, locations).map_or_else(|| Cow::Borrowed(s.data), Cow::Owned)
                };
                if slots
                    .insert(old.address, Slot { original, output: old.output, limit, used: BTreeMap::new() })
                    .is_some()
                {
                    return Err("duplicate released slot".into());
                }
            }
        }
        let proposals = anchors(file, obj, image, locations, &wanted)?;
        for idx in wanted {
            let id = (file, idx);
            let input = obj.sections[idx];
            let &base =
                proposals.get(&idx).ok_or_else(|| Unsupported(format!("no anchor for input {file}, section {idx}")))?;
            let end = base.checked_add(input.size).ok_or("copy extent overflow")?;
            if !base.is_multiple_of(input.align.max(1)) {
                return Err("misaligned read-only copy".into());
            }
            let output = if input.size == 0 {
                // A zero-size object can retain its original address or
                // mark the aligned byte after its own file's copy.
                // All references and any symbol must agree on that choice.
                if locations[&id].address == base {
                    continue;
                }
                if !boundaries.contains(&(file, base)) {
                    return Err("unanchored zero-sized replacement".into());
                }
                extra
            } else if let Some(addr) = ext.remove(&id) {
                if addr != base {
                    return Err("wrong read-only extension anchor".into());
                }
                extra
            } else {
                let (_, slot) = slots.range_mut(..=base).next_back().ok_or("copy before released slots")?;
                if end > slot.limit || slot.used.insert(base, end).is_some() {
                    return Err(format!("invalid read-only copy at {base:#x} for {id:?}").into());
                }
                slot.output
            };
            if is_merge(&input) {
                if read(image.sections[output], base, input.size)? != input.data {
                    return Err("wrong copied merge bytes".into());
                }
                copies.insert(id, (output, base));
            } else {
                locations.insert(id, Location { output, address: base });
            }
        }
        for (&start, slot) in &slots {
            slot.check(start, image)?;
        }
    }
    if !ext.is_empty() {
        return Err("unused read-only extension contribution".into());
    }
    if previous.atoms.keys().any(|id| !copies.contains_key(id)) {
        return Err("retired atom lacks a checked current placement".into());
    }
    pool.redirect(objects, &copies).map_err(|e| match e {
        bald_validate_merge::Error::Unsupported(s) => Unsupported(s),
        bald_validate_merge::Error::Contradiction(s) => Malformed(s),
    })?;
    previous.record(objects, extra, &copies);
    Ok(handoff)
}
