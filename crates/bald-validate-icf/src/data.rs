//! Hosted LLD can fold read-only objects, including relocation-bearing
//! vtables. Use a complete local output object or a checked pointer.
//! Layout checks each representative in sequence with ordinary data.
use crate::{Bad, Class, Error, Locations, resolved};
use bald_validate_bindings::{Bindings, gc::Discarded};
use bald_validate_elf::{Elf, Section};
use bald_validate_placement::Location;
use bald_validate_section_family::family;
use std::collections::BTreeMap;

fn eligible(s: &Section<'_>) -> Option<&'static [u8]> {
    if s.kind != 1 || s.size == 0 || s.size != s.data.len() as u64 {
        return None;
    }
    let name = family(s.name)?;
    matches!((name, s.flags & !0x200), (b".rodata", 2) | (b".data.rel.ro", 3)).then_some(name)
}

pub(super) fn propose(
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    bindings: &Bindings<'_>,
    dead: &Discarded,
    classes: &mut BTreeMap<u64, Class>,
    locations: &mut Locations,
) -> Result<(), Error> {
    // A merge-pool item can share a local name and size with an ordinary
    // object. Let a field propose the address when names are ambiguous.
    let mut rows = BTreeMap::new();
    for s in &image.symbols {
        if (s.bind, s.kind) != (0, 1) || s.size == 0 || s.name.is_empty() || !matches!(s.vis, 0 | 2) {
            continue;
        }
        let Some(out) = image.sections.get(s.section) else { continue };
        if !matches!(out.name, b".rodata" | b".data.rel.ro") {
            continue;
        }
        let loc = Location { output: s.section, address: s.value };
        let row = rows.entry((s.name, s.size, s.vis == 2, out.name)).or_insert(Some(loc));
        if *row != Some(loc) {
            *row = None;
        }
    }
    let outputs: BTreeMap<_, _> = image
        .sections
        .iter()
        .enumerate()
        .filter_map(|(idx, out)| matches!(out.name, b".rodata" | b".data.rel.ro").then_some((out.name, idx)))
        .collect();
    for (file, obj) in objects.iter().enumerate() {
        let mut proposals = BTreeMap::new();
        for (row, &s) in obj.symbols.iter().enumerate() {
            if s.kind != 1 || s.size == 0 || s.value != 0 || s.name.is_empty() || s.section == 0 {
                continue;
            }
            let id = (file, s.section);
            let Some(name) = obj.sections.get(s.section).filter(|src| src.size == s.size).and_then(eligible) else {
                continue;
            };
            if dead.contains(&id)
                || proposals.contains_key(&id)
                || s.bind != 0 && resolved(objects, bindings, file, row)? != Some((id, 0))
            {
                continue;
            }
            let hidden = if s.bind == 0 { s.vis == 2 } else { bindings.hidden_winner(s.name) };
            let Some(&Some(dest)) = rows.get(&(s.name, s.size, hidden, name)) else {
                continue;
            };
            proposals.insert(id, dest);
        }
        // Recover anonymous data proposals from code or a named RELRO
        // table. Placement and every user still need independent checks.
        for r in obj.relas.iter().filter(|r| matches!(r.kind, 1 | 2)) {
            let sym = obj.symbols[r.symbol];
            let id = (file, sym.section);
            if (sym.bind, sym.kind, sym.value) != (0, 3, 0)
                || sym.section == 0
                || proposals.contains_key(&id)
                || dead.contains(&id)
            {
                continue;
            }
            let Some(&output) = obj.sections.get(sym.section).and_then(eligible).and_then(|name| outputs.get(name))
            else {
                continue;
            };
            let from = (file, r.section);
            let loc = if r.kind == 2 { locations.get(&from) } else { proposals.get(&from) };
            let Some(loc) = loc else { continue };
            let src = image.sections[loc.output];
            let place = loc.address.checked_add(r.offset).ok_or("ICF pointer overflow")?;
            let offset = place.checked_sub(src.addr).ok_or("ICF pointer before output")?;
            let data = src.data.get(offset as usize..).ok_or("ICF pointer outside output")?;
            let target = match (r.kind, src.name) {
                (2, b".text") => {
                    i128::from(place) + i128::from(i32::from_le_bytes(*data.first_chunk().ok_or("short PC32")?))
                }
                (1, b".data.rel.ro") => i128::from(u64::from_le_bytes(*data.first_chunk().ok_or("short pointer")?)),
                _ => continue,
            };
            let base = target - i128::from(r.addend);
            let address = u64::try_from(base).map_err(|_| Bad("ICF data address overflow".into()))?;
            proposals.insert(id, Location { output, address });
        }
        for (id, Location { output, address }) in proposals {
            let src = obj.sections[id.1];
            let flags = src.flags & !0x200;
            let out = image.sections[output];
            let align = src.align.max(1);
            if out.kind != 1
                || out.flags != flags
                || !align.is_power_of_two()
                || !address.is_multiple_of(align)
                || address < out.addr
                || (address - out.addr).checked_add(src.size).is_none_or(|end| end > out.size)
            {
                return Err(Bad(format!("invalid data ICF placement for {id:?}")));
            }
            let class = classes.entry(address).or_default();
            if let Some(first) = class.members.first()
                && (locations[first].output != output || class.size != src.size)
            {
                return Err(Bad("inconsistent folded object extents".into()));
            }
            class.size = src.size;
            class.align = class.align.max(align);
            class.members.push(id);
            locations.insert(id, Location { output, address });
        }
    }
    // Local aliases cannot license folding an externally visible object.
    for (file, s) in bindings.winning_symbols(objects) {
        if s.vis != 2
            && let Some(loc) = locations.get(&(file, s.section))
            && matches!(image.sections[loc.output].name, b".rodata" | b".data.rel.ro")
            && classes[&loc.address].members.len() > 1
        {
            return Err(Bad("folded object with a public definition".into()));
        }
    }
    Ok(())
}
