//! GNU packed code after object replacement. The caller derives disjoint
//! cold extents for the current inputs and separately checks every symbol,
//! relocation, instruction byte and load mapping at the final locations.
use bald_validate_elf::{Elf, ReadError, Section};
use bald_validate_placement::{Location, Locations, ordinary::code_alignment_padding};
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
// All unused bytes, including those of a fully vacated slot, must trap.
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
) -> Result<(), ReadError> {
    let (main, text) = output(image, b".text")?;
    let (extra, extension) = output(image, b".bald.text")?;
    if extension.size != 0 && extension.addr < text.addr + text.size && text.addr < extension.addr + extension.size {
        return Err("overlapping replacement text outputs".into());
    }
    let mut slots = BTreeMap::new();
    let mut live = BTreeSet::new();
    let mut anchors = BTreeMap::new();
    for &file in changed {
        let obj = objects.get(file).ok_or("missing edited object")?;
        for (&id, old) in locations.range((file, 0)..=(file, usize::MAX)) {
            if old.output != main {
                continue;
            }
            let section = obj.sections.get(id.1).ok_or("missing edited section")?;
            let size = section.size;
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
            live.insert(id);
        }
        for sym in &obj.symbols {
            let id = (file, sym.section);
            if live.contains(&id)
                && sym.kind == 2
                && sym.value == 0
                && (1..=obj.sections[id.1].size).contains(&sym.size)
                && !sym.name.is_empty()
                && anchors.insert(sym.name, (id, sym)).is_some()
            {
                return Err(ReadError::Unsupported("ambiguous edited function name".into()));
            }
        }
    }
    if anchors.values().map(|(id, _)| *id).collect::<BTreeSet<_>>() != live || anchors.len() != live.len() {
        return Err(ReadError::Unsupported("expected one leading function anchor per changed code section".into()));
    }
    let mut updates = Locations::new();
    let mut added = BTreeMap::new();
    for sym in &image.symbols {
        let Some(&(id, input)) = anchors.get(sym.name) else { continue };
        let address = sym.value;
        let output = sym.section;
        let section = objects[id.0].sections[id.1];
        let align = section.align.max(1);
        // GNU localizes some hidden functions. The binding checker
        // independently establishes which definitions must be localized.
        let localized = matches!((input.bind, input.vis, sym.bind, sym.vis), (1 | 2, 2, 0, 0));
        if (sym.kind, sym.size) != (2, input.size)
            || !localized && (sym.bind, sym.vis) != (input.bind, input.vis)
            || !address.is_multiple_of(align)
            || updates.insert(id, Location { address, output }).is_some()
        {
            return Err(format!("inconsistent replacement function at {address:#x}").into());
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
    let mut cursor = text.addr;
    for (address, slot) in slots {
        if address < cursor {
            return Err("overlapping released text slots".into());
        }
        cursor = address + slot.size;
        let start = address + slot.used - text.addr;
        let gap = &text.data[start as usize..(cursor - text.addr) as usize];
        if gap.iter().any(|&b| b != 0xcc) {
            return Err(format!("unexplained released code at {:#x}", text.addr + start).into());
        }
    }
    // Extensions grow consecutively. Admit only required alignment gaps.
    let mut cursor = extension.addr;
    for (address, (size, align)) in added {
        if cursor.checked_next_multiple_of(align) != Some(address)
            || address.checked_add(size).is_none_or(|end| end > extension.addr + extension.size)
            || !code_alignment_padding(
                &extension.data[(cursor - extension.addr) as usize..(address - extension.addr) as usize],
            )
        {
            return Err("invalid replacement text extension".into());
        }
        cursor = address + size;
    }
    if cursor != extension.addr + extension.size {
        return Err("unexplained replacement text tail".into());
    }
    locations.extend(updates);
    Ok(())
}
