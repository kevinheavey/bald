use bald_binary_read::{read_u32_le, read_u64_le};
use bald_macho_ids::{AtomId, InputSymbolId, ObjectId, OutputSectionId, PersonalityId, SymbolId};
use bald_macho_incr_image::image::OutputImage;
use bald_macho_incr_image::overlay::Overlay;
use bald_macho_incr_place::place::Mini;
use bald_macho_names::SymbolKey;
use bald_macho_unwind::Fde;
use bald_macho_unwind_table::UnwindEntry;
use rustc_hash::{FxHashMap, FxHashSet};

pub fn rewrite(
    par: &bald_par::Par,
    mini: &Mini,
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    frames: &[(u64, Vec<u8>)],
) -> Result<(), String> {
    let Some(out) = (mini.out_secs.iter()).position(|section| {
        section.in_segment(bald_macho_types::Segment::Text)
            && section.is_section(bald_macho_types::SectionKind::UnwindInfo)
    }) else {
        // An image without the table cannot take a changed object's frames.
        let frames = (mini.objects.iter().flat_map(|object| &object.sections)).any(|section| {
            section.size != 0
                && (section.is_section(bald_macho_types::SectionKind::CompactUnwind)
                    || section.is_section(bald_macho_types::SectionKind::EhFrame))
        });
        return if frames { Err("changed objects bring unwind information the image lacks".into()) } else { Ok(()) };
    };
    let section = &mini.out_secs[out];
    // Unchanged pages of the section stay out of the overlay: read from the
    // old file's map where the patch has not changed them.
    let (at, len) = (u64::from(section.offset), section.extent.allocated() as usize);
    let decoded = match overlay.map().filter(|_| overlay.untouched(at, len)) {
        Some(map) => map.get(at as usize..at as usize + len).and_then(bald_macho_unwind_table::decode),
        None => bald_macho_unwind_table::decode(&overlay.peek(at, len).ok_or("__unwind_info lies outside the file")?),
    };
    let (mut entries, personalities, end_off) = decoded.ok_or("__unwind_info is not one bald wrote")?;
    let base = image.base();
    let ranges = bald_macho_incr_ranges::Ranges::new(&mini.old_ranges);
    let mut freed = ranges.ascending();
    entries.retain(|entry| !freed(base + u64::from(entry.func_off)));
    // The changed objects' personalities, by the GOT slot the array names.
    let mut personality_indices: FxHashMap<SymbolKey, PersonalityId> = FxHashMap::default();
    for (object_index, object) in mini.objects.iter().enumerate() {
        // Section relocations repeat the same personality across handlers.
        // Resolve each pointer once, rather than scanning the symbol table
        // once per handler. Extern relocations need no cache or symbol scan.
        let mut local_personalities = FxHashSet::default();
        for section in
            object.sections.iter().filter(|section| section.is_section(bald_macho_types::SectionKind::CompactUnwind))
        {
            for relocation in section.relocs.iter().filter(|r| r.r_address % 32 == 16) {
                let symbol = if relocation.is_extern() {
                    SymbolId::from_raw(relocation.symbolnum())
                } else {
                    let bytes = object.section_bytes(section);
                    let address = usize::try_from(relocation.r_address)
                        .ok()
                        .and_then(|at| read_u64_le(bytes, at))
                        .ok_or("a changed object's personality pointer is unreadable")?;
                    let key = (relocation.symbolnum(), relocation.field_width(), address);
                    if !local_personalities.insert(key) {
                        continue;
                    }
                    object
                        .pointer_symbol(bytes, relocation)
                        .ok_or("a changed object's personality has no external symbol")?
                };
                let name =
                    mini.object_names.get(InputSymbolId::new(ObjectId::from_usize_unchecked(object_index), symbol));
                let input_symbol = InputSymbolId::new(ObjectId::from_usize_unchecked(object_index), symbol);
                let key = SymbolKey::new(name, input_symbol, object.symbols[symbol.index()].is_ext());
                let slot = match key {
                    SymbolKey::Name(name) => mini.imports.got.get(&name).or_else(|| mini.imports.local_got.get(&name)),
                    SymbolKey::Local(symbol) => mini.imports.local_got_symbol.get(&symbol),
                }
                .ok_or("a changed object needs a personality's GOT slot the image lacks")?;
                let offset = u32::try_from(slot - base).map_err(|_| "a personality lies out of reach")?;
                let index = (personalities.iter())
                    .position(|&known| known == offset)
                    .ok_or("a changed object needs a new personality")?;
                personality_indices.insert(key, PersonalityId::from_usize_unchecked(index));
            }
        }
    }
    // The changed objects' frames, by function, at their offset in
    // `__eh_frame`, which DWARF-mode entries carry.
    let eh_frame = (mini.out_secs.iter())
        .find(|section| {
            section.in_segment(bald_macho_types::Segment::Text)
                && section.is_section(bald_macho_types::SectionKind::EhFrame)
        })
        .map_or(0, |section| section.addr);
    let mut fde_offsets: Vec<Fde> = (frames.iter())
        .flat_map(|(address, bytes)| {
            let shift = (address - eh_frame) as u32;
            bald_macho_unwind::fde_offsets(bytes, *address)
                .into_iter()
                .map(move |fde| Fde { offset: fde.offset + shift, ..fde })
        })
        .collect();
    fde_offsets.sort_by_key(|fde| (fde.address, fde.length == 0));
    fde_offsets.dedup_by_key(|fde| fde.address);
    let arch = image.head.arch64();
    // The last slot has nothing after it to end its function, and past a
    // branch's reach a slot may hold a thunk after its code.
    let slots: FxHashMap<AtomId, u64> = (mini.placed.iter())
        .filter(|(_, _, new)| {
            let out = &mini.out_secs[new.out_sec as usize];
            out.extent.allocated() < bald_macho_types::ARM64_BRANCH_SPAN
                && new.addr + new.slot < out.addr + mini.cursors[new.out_sec as usize]
        })
        .map(|(object, atom, new)| (AtomId::from_indices_unchecked(*object, *atom), new.addr + new.slot))
        .collect();
    let inputs = bald_macho_unwind_write::UnwindInfoInputs {
        arch,
        unwind_sec: OutputSectionId::from_usize_unchecked(out),
        out_secs: &mini.out_secs,
        placements: &mini.placements,
        objects: &mini.objects,
        imports: &mini.imports,
        object_names: &mini.object_names,
        personality_indices: &personality_indices,
        globals: &mini.globals,
        fde_offsets: &fde_offsets,
        base,
        folds: None,
        compressed: false,
        room: bald_macho_unwind_write::Room::Slots(&slots),
    };
    // What a patch leaves in the room it freed (nothing, or a thunk) has no
    // unwind information, nor has the function before it any to lend.
    let vacated = ranges.bounds().filter_map(|(from, _)| u32::try_from(from.checked_sub(base)?).ok());
    let mut added: Vec<_> = vacated.map(|func_off| UnwindEntry { func_off, encoding: 0, lsda_off: None }).collect();
    let mut end = end_off;
    for object in 0..mini.objects.len() {
        let (entries, object_end) =
            bald_macho_unwind_write::object_entries(&inputs, object).map_err(|error| error.to_string())?;
        added.extend(entries);
        end = end.max(object_end);
    }
    let (entries, end) = bald_macho_unwind_write::complete_added(par, &inputs, entries, added, end, end_off);
    let blob = bald_macho_unwind_table::encode(&entries, &personalities, end).map_err(|error| error.to_string())?;
    publish_table(par, image, overlay, section, blob)
}

#[inline(always)]
fn publish_table(
    par: &bald_par::Par,
    image: &OutputImage,
    overlay: &mut Overlay<'_, '_>,
    section: &bald_macho_core::OutSec,
    blob: Vec<u8>,
) -> Result<(), String> {
    if blob.len() > section.extent.allocated() as usize {
        return Err("__unwind_info has no room left".into());
    }
    // The header advertises the table, not the reserve after it. A full
    // link sizes the section to its estimate, zero-padding the table; keep
    // that size unless the table outgrew it, as a reader stops at the
    // advertised size and would miss the entries past it.
    let size = blob.len() as u64;
    let at = u64::from(section.offset);
    overlay.write_apart(par, at, &blob).ok_or("__unwind_info lies outside the file")?;
    overlay.zero(at + size, section.extent.allocated() - size).ok_or("__unwind_info lies outside the file")?;
    let header = section_header(image, &section.segname, &section.sectname).ok_or("missing __unwind_info header")?;
    let advertised = overlay.peek(header + 40, 8).and_then(|bytes| read_u64_le(&bytes, 0));
    let advertised = advertised.ok_or("the __unwind_info header cannot be read")?;
    if size > advertised {
        overlay.write(header + 40, &size.to_le_bytes()).ok_or("__unwind_info header cannot be updated")?;
    }
    Ok(())
}

/// The file offset of the `section_64` header naming `segname,sectname`.
fn section_header(image: &OutputImage, segname: &str, sectname: &str) -> Option<u64> {
    let mut index = 0;
    for segment in &image.segments {
        let count = read_u32_le(&image.head, segment.command + 64)? as usize;
        for i in 0..count {
            let section = image.sections.get(index)?;
            index += 1;
            if section.segname == segname && section.sectname == sectname {
                return Some((segment.command + 72 + i * 80) as u64);
            }
        }
    }
    None
}
