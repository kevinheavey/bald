//! Check GNU hosted re-placement from the current objects and image.
//!
//! The ordinary layout gives disjoint candidate slots. A whole, live,
//! read-only contribution in a patch load identifies a file whose cold
//! slots may be reused. No cache claims or linker-produced IDs are used.
//! Check every consumed byte or field again at the recovered placement.
#![forbid(unsafe_code)]
mod anchor;
pub mod retired;
pub mod text;

use bald_validate_elf::ReadError::{Malformed, Unsupported};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use bald_validate_merge::{Pool, is_merge};
use bald_validate_placement::{Location, Locations};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);

fn output<'a>(image: &Elf<'a>, name: &[u8]) -> Result<(usize, Section<'a>), ReadError> {
    let mut list = image.sections.iter().copied().enumerate().filter(|(_, s)| s.name == name);
    let Some((i, s)) = list.next() else { return Err("missing patch load".into()) };
    if list.next().is_some() || s.data.len() as u64 != s.size || s.addr.checked_add(s.size).is_none() {
        return Err("invalid patch load".into());
    }
    Ok((i, s))
}

fn read(s: Section<'_>, addr: u64, size: u64) -> Result<&[u8], ReadError> {
    let at = addr.checked_sub(s.addr).ok_or("placement before section")?;
    let end = at.checked_add(size).ok_or("overflowing placement")?;
    s.data.get(at as usize..end as usize).ok_or_else(|| "placement outside section".into())
}

fn table(s: Section<'_>) -> bool {
    matches!(s.name, b".rodata" | b".gcc_except_table")
}

// A compiler switch table has consecutive PC32 words targeting one
// local code section. The addend includes the entry offset, so each
// result is relative to the table start. Recover its bytes at the old
// address to check the unclaimed parts of a released slot.
fn switch_words(id: Id, obj: &Elf<'_>, base: u64, locations: &Locations) -> Option<Vec<u8>> {
    let section = obj.sections[id.1];
    if section.name != b".rodata"
        || section.kind != 1
        || section.flags != 2
        || section.size != section.data.len() as u64
        || section.data.is_empty()
        || section.data.iter().any(|b| *b != 0)
    {
        return None;
    }
    let mut bytes = Vec::new();
    let mut code = None;
    for r in obj.relas.iter().filter(|r| r.section == id.1) {
        let sym = obj.symbols.get(r.symbol)?;
        let text = obj.sections.get(sym.section)?;
        let loc = locations.get(&(id.0, sym.section))?;
        let target = i128::from(r.addend) - i128::from(r.offset);
        if r.kind != 2
            || r.offset != bytes.len() as u64
            || sym.bind != 0
            || sym.kind != 3
            || sym.value != 0
            || text.flags != 6
            || !(0..i128::from(text.size)).contains(&target)
            || code.replace(sym.section).is_some_and(|earlier| earlier != sym.section)
        {
            return None;
        }
        let disp = i32::try_from(i128::from(loc.address) + target - i128::from(base)).ok()?;
        bytes.extend_from_slice(&disp.to_le_bytes());
    }
    (bytes.len() == section.data.len()).then_some(bytes)
}

// This selection is only a proposal. Each proposed extension contribution
// must also have an independent anchor and satisfy every live use.
fn extension(
    objects: &[Elf<'_>],
    dead: &BTreeSet<Id>,
    image: &Elf<'_>,
    out: Section<'_>,
    locations: &Locations,
    retired: &BTreeMap<Id, &[u8]>,
) -> Result<BTreeMap<Id, u64>, ReadError> {
    let mut proposals = BTreeMap::new();
    let mut known = BTreeSet::new();
    let mut current = 0usize;
    while current < out.data.len() {
        let mut candidates = Vec::new();
        let mut best = (0, false);
        for (f, obj) in objects.iter().enumerate() {
            for (i, s) in obj.sections.iter().enumerate() {
                if s.data.is_empty()
                    || s.data.len() < best.0
                    || s.flags & 7 != 2
                    || !s.name.starts_with(b".rodata")
                    || !out.data[current..].starts_with(s.data)
                    || !(out.addr + current as u64).is_multiple_of(s.align.max(1))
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
        let address = out.addr + current as u64;
        if candidates.len() != 1 {
            // A checked change can identify a copy even if its payload
            // was damaged. Use that proposal only to reach the ordinary
            // exact-content check. It cannot authorize changed bytes.
            if candidates.is_empty() {
                // A whole switch table has no stable payload bytes.
                // Its independent reference can identify the contribution;
                // the ordinary relocation checks still verify every word.
                for &id @ (file, section) in locations.keys() {
                    let obj = objects.get(file).ok_or("invalid ordinary input")?;
                    let s = obj.sections.get(section).ok_or("invalid ordinary section")?;
                    if s.size == out.size - current as u64
                        && !dead.contains(&id)
                        && switch_words(id, obj, address, locations).is_some()
                    {
                        candidates.push(id);
                    }
                }
                for &id @ (file, section) in retired.keys() {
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
            }
            // One local reference can disambiguate equal payloads. Treat
            // the old source location as a hint only. Recheck all anchors
            // after recovering final code addresses in update().
            candidates.retain(|&(f, i)| {
                let obj = &objects[f];
                obj.relas.iter().any(|r| {
                    let Some(sym) = obj.symbols.get(r.symbol) else { return false };
                    sym.bind == 0
                        && sym.section == i
                        && matches!(field_anchor(f, r, sym.value, image, locations), Ok(Some(base)) if base == address)
                })
            });
        }
        let [id] = candidates.as_slice() else {
            return Err(Unsupported(format!("no unique read-only extension contribution at {current:#x}")));
        };
        if proposals.insert(*id, address).is_some() {
            return Err("duplicate read-only extension contribution".into());
        }
        known.insert(id.0);
        current += objects[id.0].sections[id.1].data.len();
    }
    if proposals.is_empty() {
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
    retired: &BTreeMap<Id, &[u8]>,
) -> Result<(), ReadError> {
    let (extra, ro) = output(image, b".bald.rodata")?;
    if ro.flags != 2 || output(image, b".bald.data")?.1.size != 0 {
        return Err(Unsupported("expected read-only and text replacements".into()));
    }
    let mut ext = extension(objects, dead, image, ro, locations, retired)?;
    let boundaries: BTreeSet<_> = ext.iter().map(|(&(f, i), &addr)| (f, addr + objects[f].sections[i].size)).collect();
    let changed: Vec<_> = ext.keys().map(|id| id.0).collect::<BTreeSet<_>>().into_iter().collect();
    text::update_text(objects, image, &changed, locations)?;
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
                let limit = old.address.checked_add(s.size).ok_or("slot overflow")?;
                let original = match switch_words(id, obj, old.address, locations) {
                    Some(bytes) => Cow::Owned(bytes),
                    None => Cow::Borrowed(s.data),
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
    if retired.keys().any(|id| !copies.contains_key(id)) {
        return Err("retired atom lacks a checked current placement".into());
    }
    pool.redirect(objects, &copies).map_err(|e| match e {
        bald_validate_merge::Error::Unsupported(s) => Unsupported(s),
        bald_validate_merge::Error::Contradiction(s) => Malformed(s),
    })
}
