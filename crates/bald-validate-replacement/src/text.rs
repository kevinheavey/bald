//! GNU packed code after object replacement. The caller derives disjoint
//! cold extents for the current inputs and separately checks every symbol,
//! relocation, instruction byte and load mapping at the final locations.
use super::{Id, retired::Inputs};
use bald_validate_elf::{Elf, ReadError, Rela, Section};
use bald_validate_placement::{Location, Locations, forward::Forwarders, ordinary::code_alignment_padding};
use std::collections::{BTreeMap, BTreeSet};

fn output<'a>(image: &Elf<'a>, name: &[u8]) -> Result<(usize, Section<'a>), ReadError> {
    let mut found = image.sections.iter().copied().enumerate().filter(|(_, s)| s.name == name);
    let Some((index, s)) = found.next() else {
        return Err(format!("missing replacement {:?}", String::from_utf8_lossy(name)).into());
    };
    if found.next().is_some()
        || s.kind != 1
        || s.flags != 6
        || s.size != s.data.len() as u64
        || s.addr.checked_add(s.size).is_none()
    {
        return Err("invalid replacement text output".into());
    }
    Ok((index, s))
}

// A released slot can have one current owner at the original start.
// Unused bytes must trap except for a checked entry jump.
struct Slot {
    size: u64,
    used: u64,
}

/// Re-place whole code sections, which can contain several functions.
/// Only a function at offset zero can anchor a slot. Its size must not
/// truncate the checked extent of the entire section. A symbol supplies
/// a proposed location, never evidence of liveness or slot eligibility.
pub fn update_text(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    changed: &[usize],
    locations: &mut Locations,
    previous: &Inputs<'_>,
) -> Result<Handoff, ReadError> {
    let (main, text) = output(image, b".text")?;
    let (extra, extension) = output(image, b".bald.text")?;
    if extension.size != 0 && extension.addr < text.addr + text.size && text.addr < extension.addr + extension.size {
        return Err("overlapping replacement text outputs".into());
    }
    let mut slots = BTreeMap::new();
    let mut live = BTreeSet::new();
    let mut anchors = BTreeMap::new();
    let mut old_functions = BTreeMap::new();
    for &file in changed {
        let obj = objects.get(file).ok_or("missing edited object")?;
        if let Some(group) = previous.released.get(&file) {
            for (index, &(address, size)) in group.addresses.iter().enumerate() {
                if size == 0 {
                    continue;
                }
                if address < text.addr
                    || address.checked_add(size).is_none_or(|end| end > text.addr + text.size)
                    || slots.insert(address, Slot { size, used: 0 }).is_some()
                {
                    return Err("invalid collected text slot".into());
                }
                for (offset, name) in group.functions.get(&index).into_iter().flatten() {
                    old_functions.insert(address + offset, name);
                }
            }
            live.extend(group.live.iter().map(|&i| (file, i)));
        }
        for (&id, old) in locations.range((file, 0)..=(file, usize::MAX)) {
            if old.output != main {
                continue;
            }
            let section = obj.sections.get(id.1).ok_or("missing edited section")?;
            let size = previous.prior.text.get(&id).copied().unwrap_or(section.size);
            if size == 0 {
                continue;
            }
            if section.flags & 6 != 6
                || !section.align.max(1).is_power_of_two()
                || old.address < text.addr
                || old.address.checked_add(size).is_none_or(|end| end > text.addr + text.size)
                || slots.insert(old.address, Slot { size, used: 0 }).is_some()
            {
                return Err("invalid released text slot".into());
            }
            for (offset, name) in previous.entries.get(&id).into_iter().flatten() {
                old_functions.insert(old.address + offset, name);
            }
            live.insert(id);
        }
        for sym in &obj.symbols {
            let id = (file, sym.section);
            if live.contains(&id)
                && sym.kind == 2
                && sym.value == 0
                && (1..=obj.sections[id.1].size).contains(&sym.size)
                && !sym.name.is_empty()
            {
                anchors.entry(sym.name).or_insert_with(Vec::new).push((id, sym));
            }
        }
    }
    if anchors.values().flatten().map(|(id, _)| *id).collect::<BTreeSet<_>>() != live {
        return Err(ReadError::Unsupported("expected one leading function anchor per changed code section".into()));
    }
    let mut updates = Locations::new();
    let mut matched = BTreeSet::new();
    let mut added = BTreeMap::new();
    for sym in &image.symbols {
        let Some(group) = anchors.get(sym.name) else { continue };
        let mut matches = group.iter().filter(|(id, input)| {
            group.len() == 1 || bald_validate_history::anchors::local_body(&objects[id.0], input, image, sym)
        });
        let Some(&(id, input)) = matches.next() else { continue };
        if matches.next().is_some() {
            return Err(ReadError::Unsupported("indistinguishable edited local functions".into()));
        }
        let address = sym.value;
        let output = sym.section;
        // GCC can emit the same local clone in many archive members.
        // Only a released slot can anchor this one. The symbol checker
        // still checks every local name and address as a multiset.
        if input.bind == 0 && sym.bind == 0 && output == main && !slots.contains_key(&address) {
            continue;
        }
        let section = objects[id.0].sections[id.1];
        let align = section.align.max(1);
        // GNU localizes some hidden functions. The binding checker
        // independently establishes which definitions must be localized.
        let localized = matches!((input.bind, input.vis, sym.bind, sym.vis), (1 | 2, 2, 0, 0));
        if (sym.kind, sym.size) != (2, input.size)
            || !localized && (sym.bind, sym.vis) != (input.bind, input.vis)
            || !address.is_multiple_of(align)
        {
            return Err(format!("inconsistent replacement function at {address:#x}").into());
        }
        // Distinct aliases can share an entry, but each input anchor
        // can justify only one output symbol, even at the same address.
        if !matched.insert((id, sym.name)) {
            return Err("duplicate edited function symbol".into());
        }
        let location = Location { address, output };
        if let Some(previous) = updates.insert(id, location) {
            if previous != location {
                return Err("conflicting edited entry aliases".into());
            }
            continue;
        }
        if output == main {
            let slot = slots.get_mut(&address).ok_or("replacement outside released slots")?;
            if slot.used != 0 || section.size > slot.size {
                return Err("duplicate or oversized replacement in released slot".into());
            }
            slot.used = section.size;
        } else if output != extra || added.insert(address, (section.size, align)).is_some() {
            return Err("unavailable replacement function location".into());
        }
    }
    if updates.len() != live.len() {
        return Err("missing changed function symbol".into());
    }
    let ibt = bald_validate_elf::properties::ibt(image)?;
    let width = if ibt { 9 } else { 5 };
    let mut handoff = Handoff::default();
    if !previous.packed_crt()
        && let Some(id) = previous.main
        && let (Some(old), Some(new)) = (locations.get(&id), updates.get(&id))
        && new.output == extra
    {
        let slot = slots.get_mut(&old.address).ok_or("missing previous main slot")?;
        let start = (old.address - text.addr) as usize;
        let code = &text.data[start..start + slot.size as usize];
        let code = if ibt { code.strip_prefix(&ENDBR64).ok_or("missing main ENDBR64")? } else { code };
        if slot.used != 0
            || !matches!(code, [0xe9, ..])
            || code.len() < 5
            || old.address.checked_add(width).and_then(|next| relative(next, &code[1..5])) != Some(new.address)
        {
            return Err("wrong forwarding jump for main".into());
        }
        slot.used = width;
        let source = startup(objects, image.entry, locations)?;
        handoff.entry = Some((source, old.address, new.address));
        handoff.main = Some(id);
    }
    let mut jumps = Vec::new();
    let mut cursor = text.addr;
    for (address, slot) in slots {
        if address < cursor {
            return Err("overlapping released text slots".into());
        }
        cursor = address + slot.size;
        let start = address + slot.used - text.addr;
        let gap = &text.data[start as usize..(cursor - text.addr) as usize];
        let mut gap = gap;
        while let Some(skip) = gap.iter().position(|&b| b != 0xcc) {
            gap = &gap[skip..];
            let site = cursor - gap.len() as u64;
            let forwarding = if ibt { gap.starts_with(&ENDBR64) } else { gap[0] == 0xe9 };
            if slot.used != 0 || !forwarding {
                return Err(format!("unexplained released code at {site:#x}").into());
            }
            let name = old_functions.get(&site).ok_or("unidentified released code jump")?;
            let (code, rest) = gap.split_at_checked(width as usize).ok_or("truncated released code jump")?;
            jumps.push((site, *name, code));
            gap = rest;
        }
    }
    // A later replacement can repack the previously checked range
    // and append to it. Retired bytes must trap. Beyond the old end
    // there is still no license for gaps other than required alignment.
    let end = extension.addr + extension.size;
    let prior_end = match previous.prior_text() {
        Some((base, size)) if base == extension.addr && size <= extension.size => base + size,
        Some(_) => return Err("changed text reservation".into()),
        None => extension.addr,
    };
    let gap = |a: u64, b: u64| &extension.data[(a - extension.addr) as usize..(b - extension.addr) as usize];
    let mut cursor = extension.addr;
    for (address, (size, align)) in added {
        if address < cursor || address.checked_add(size).is_none_or(|limit| limit > end) {
            return Err("invalid replacement text extension".into());
        }
        let start = cursor.max(prior_end.min(address));
        if gap(cursor, start).iter().any(|&b| b != 0xcc) {
            return Err("unexplained retired code".into());
        }
        if start.checked_next_multiple_of(align) != Some(address) || !code_alignment_padding(gap(start, address)) {
            return Err("invalid replacement text extension".into());
        }
        cursor = address + size;
    }
    if cursor < prior_end {
        if gap(cursor, prior_end).iter().any(|&b| b != 0xcc) {
            return Err("unexplained retired code".into());
        }
        cursor = prior_end;
    }
    if cursor != extension.addr + extension.size {
        // A single new imported call may have an 8-byte eager jump
        // stub in the extension. The client must consume the exact GOT
        // target and every call site must reach the stub.
        let tail = &extension.data[(cursor - extension.addr) as usize..];
        let next = cursor.checked_next_multiple_of(8).ok_or("stub address overflow")?;
        let Some((pad, stub)) = tail.split_at_checked((next - cursor) as usize) else {
            return Err("short replacement text tail".into());
        };
        if previous.packed_crt()
            || handoff.entry.is_none()
            || pad.iter().any(|&v| v != 0xcc)
            || !matches!(stub, [0xff, 0x25, _, _, _, _, 0xcc, 0xcc])
        {
            return Err("unexplained replacement text tail".into());
        }
        let target = relative(next + 6, &stub[2..6]).ok_or("GOT jump overflow")?;
        handoff.stub = Some((next, target));
    }
    locations.extend(updates);
    handoff.forwarding = Forwarders::collected(objects, image, locations, &jumps).map_err(|e| match e {
        bald_validate_placement::Error::Unsupported(s) => ReadError::Unsupported(s),
        bald_validate_placement::Error::Contradiction(s) => ReadError::Malformed(s),
    })?;
    Ok(handoff)
}

fn relative(next: u64, displacement: &[u8]) -> Option<u64> {
    next.checked_add_signed(i64::from(i32::from_le_bytes(displacement.try_into().ok()?)))
}

/// Static packed links preserve function addresses. Hosted startup has
/// a separate, narrowly checked glibc argument to __libc_start_main.
#[derive(Default, Debug)]
pub struct Handoff {
    pub forwarding: Forwarders,
    pub main: Option<Id>,
    pub stub: Option<(u64, u64)>,
    entry: Option<((Id, u64), u64, u64)>,
    pinned: BTreeMap<Vec<u8>, (u64, u64)>,
}

impl Handoff {
    /// A packed function can have two distinct addresses. Its ordinary
    /// symbol and unwind rows describe the new body. All pointers must
    /// still agree on the original entry, even across subsequent moves.
    pub fn pin(&mut self, prior: &bald_validate_slots::image::Prior<'_>) -> Result<(), ReadError> {
        if self.forwarding.entries().next().is_none() {
            return Ok(());
        }
        let mut old = BTreeMap::new();
        for sym in &prior.elf.symbols {
            if (sym.bind, sym.kind, sym.vis) == (1, 2, 0)
                && prior.elf.sections.get(sym.section).is_some_and(|s| s.name == b".text")
            {
                old.insert(sym.name, sym.value);
            }
        }
        for (entry, _, name) in prior.forwarding.entries() {
            old.insert(name, entry);
        }
        for (entry, body, name) in self.forwarding.entries() {
            if old.get(name) != Some(&entry) || self.pinned.insert(name.to_vec(), (entry, body)).is_some() {
                return Err("changed packed function entry".into());
            }
        }
        Ok(())
    }

    pub fn route(
        &self,
        source: Id,
        r: &Rela,
        sym: bald_validate_elf::Symbol<'_>,
        canonical: u64,
        direct: &BTreeMap<u64, u64>,
    ) -> Result<u64, ReadError> {
        if sym.bind != 0
            && let Some(&(entry, body)) = self.pinned.get(sym.name)
        {
            // Only a decoded branch may bypass the stable public entry.
            if (r.kind, r.addend) == (4, -4) && direct.contains_key(&r.offset) {
                return Ok(canonical);
            }
            if canonical != body {
                return Err("wrong packed function definition".into());
            }
            return match (r.kind, r.addend) {
                (1 | 10 | 11, 0) | (2 | 9 | 41 | 42, -4) => Ok(entry),
                _ => Err(ReadError::Unsupported("offset into a forwarded packed function".into())),
            };
        }
        if let Some(((start, offset), via, dest)) = self.entry
            && source == start
            && (r.offset, r.kind, r.addend) == (offset, 42, -4)
            && canonical == dest
        {
            return Ok(via);
        }
        Ok(canonical)
    }
}

const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];

// Exact SysV x86-64 glibc entry stub: load main into RDI and immediately
// call the runtime. No arbitrary pointer use can rely on jump equivalence.
fn startup(objects: &[Elf<'_>], entry: u64, locations: &Locations) -> Result<(Id, u64), ReadError> {
    const START: &[u8] = &[
        0x31, 0xed, 0x49, 0x89, 0xd1, 0x5e, 0x48, 0x89, 0xe2, 0x48, 0x83, 0xe4, 0xf0, 0x50, 0x54, 0x45, 0x31, 0xc0,
        0x31, 0xc9, 0x48, 0x8b, 0x3d, 0, 0, 0, 0, 0xff, 0x15, 0, 0, 0, 0, 0xf4,
    ];
    let mut start = None;
    for (f, obj) in objects.iter().enumerate() {
        for r in &obj.relas {
            let sym = obj.symbols.get(r.symbol).ok_or("invalid startup symbol")?;
            if sym.name != b"main" || sym.bind == 0 {
                continue;
            }
            let id = (f, r.section);
            let section = obj.sections.get(r.section).ok_or("invalid startup section")?;
            let (code, offset) = match section.data.strip_prefix(&ENDBR64) {
                Some(body) => (body, 27),
                None => (section.data, 23),
            };
            let mut rows = obj.relas.iter().filter(|t| t.section == r.section && t.offset != offset);
            if start.replace((id, offset)).is_some()
                || locations.get(&id).is_none_or(|loc| loc.address != entry)
                || code != START
                || section.flags != 6
                || (sym.section, sym.bind, r.offset, r.kind, r.addend) != (0, 1, offset, 42, -4)
                || !rows.next().is_some_and(|t| {
                    (t.offset, t.kind, t.addend) == (offset + 6, 41, -4)
                        && obj
                            .symbols
                            .get(t.symbol)
                            .is_some_and(|s| s.name == b"__libc_start_main" && (s.section, s.bind) == (0, 1))
                })
                || rows.next().is_some()
            {
                return Err(ReadError::Unsupported("unexpected reference to forwarded main".into()));
            }
        }
    }
    start.ok_or_else(|| ReadError::Unsupported("missing glibc entry".into()))
}
