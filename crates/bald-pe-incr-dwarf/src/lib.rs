//! A re-placing patch keeps each object's DWARF if it still describes the
//! new image. Otherwise it appends the relocated contributions and empties
//! the old units, address ranges, frames and names (`bald_dwarf_retire`),
//! so a debugger sees one description of each function.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::section_family::is_dwarf;
use bald_dwarf_retire::{EMPTIED, EMPTY_ABBREVIATIONS, Width, jumps, supported};
use bald_pe_incr_image::image::Image;
use bald_pe_incr_model::SectionState;
use bald_pe_incr_place::place::Layout;
use bald_pe_incr_state::state::State;
use bald_pe_incr_tables::headers::Headers;
use bald_pe_write_plan::NO_RVA;
mod tail;

/// How far patches grow a debug section, past three times what the full
/// link made it: what they replace stays in the file until a full link.
const GROWTH: u64 = 8 << 20;

type Objects<'a, 'data> = &'a [(usize, CoffObject<'data>)];

/// The changed objects' old contributions to debug sections, in their order.
pub struct Old(Vec<Vec<SectionState>>);

/// Whether GNU ld's emulation made the image, by its linker version.
fn gnu(headers: &Headers, image: &Image<'_>) -> bool {
    image.read(headers.optional + 2, 2).is_some_and(|version| version.as_ref() == [2, 44])
}

/// Take the debug contributions out of the changed objects' records, so that
/// placement neither reuses nor clears them.
pub fn detach(state: &mut State<'_>, objects: Objects<'_, '_>) -> Old {
    let outputs = &state.outputs;
    let debug = |s: &mut SectionState| is_dwarf(&outputs[s.out as usize].name);
    Old(objects
        .iter()
        .map(|(oi, _)| match &mut state.objects[*oi].detail {
            Some(detail) => detail.sections.extract_if(.., debug).collect(),
            None => Vec::new(),
        })
        .collect())
}

/// A section's name without the function GCC puts after a `$`.
fn base(name: &[u8]) -> &[u8] {
    name.split(|&byte| byte == b'$').next().unwrap_or(name)
}

/// The debug sections of `object` that a full link would keep.
fn kept(object: &CoffObject<'_>, layout: &Layout) -> Result<Vec<usize>, String> {
    let mut kept = Vec::new();
    for (si, section) in object.sections.iter().enumerate() {
        let name = object.section_name_at(si);
        let refused = || format!("{}: {} is not patched", object.name, String::from_utf8_lossy(name));
        // A full link reads it as the `.debug_*` section it holds.
        if name.starts_with(b".zdebug_") {
            return Err(refused());
        }
        if !is_dwarf(name)
            || section.size_of_raw_data == 0
            || section.characteristics & bald_coff_types::IMAGE_SCN_LNK_REMOVE != 0
        {
            continue;
        }
        if !supported(base(name)) {
            return Err(refused());
        }
        if section.characteristics & bald_coff_types::IMAGE_SCN_LNK_COMDAT != 0 {
            // `.debug_frame$f` goes with `.text$f`. Other objects can refer
            // to any other shared section, such as `-g3`'s macros.
            let function = name.strip_prefix(b".debug_frame$").ok_or_else(refused)?;
            let code = (0..object.sections.len())
                .find(|&code| object.section_name_at(code).strip_prefix(b".text$") == Some(function))
                .ok_or_else(refused)?;
            if layout.outs[code].is_none() {
                continue;
            }
        }
        kept.push(si);
    }
    Ok(kept)
}

/// Whether the object's record keeps a COMDAT that the object no longer has:
/// a full link would describe the copy of another object.
fn keeps_lost_copy(
    par: &bald_par::Par,
    state: &State<'_>,
    (oi, object): &(usize, CoffObject<'_>),
    layout: &Layout,
) -> Result<bool, String> {
    let roles = bald_pe_comdat::comdat_info(object).map_err(|error| error.to_string())?;
    let keys = state.section_keys.get(*oi, object.data, || bald_pe_incr_model::keys::section_keys(par, object, &roles));
    let own: rustc_hash::FxHashSet<&[u8]> =
        keys.iter().zip(&layout.outs).filter(|(_, out)| out.is_some()).map(|(key, _)| key.as_slice()).collect();
    Ok(layout.detail.sections.iter().any(|s| s.capacity != 0 && !own.contains(s.key.as_slice())))
}

/// Relocate `bytes`, the debug section `si`. `starts` is where the object's
/// own debug sections lie in their outputs.
fn relocate(
    state: &State<'_>,
    object: &CoffObject<'_>,
    layout: &Layout,
    si: usize,
    bytes: &mut [u8],
    starts: &rustc_hash::FxHashMap<usize, u64>,
    gnu: bool,
) -> Result<(), String> {
    use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64 as X64, IMAGE_FILE_MACHINE_ARM64 as ARM64};
    use bald_coff_types::{IMAGE_FILE_MACHINE_I386 as X86, IMAGE_SYM_CLASS_EXTERNAL};
    use bald_pe_output_field::discarded::{self, Erased};
    let name = object.section_name_at(si);
    let malformed = || format!("{}: a relocation is outside {}", object.name, String::from_utf8_lossy(name));
    for r in object.relocs(si) {
        // An address of four or eight bytes, or an offset in a section.
        let (wide, offset) = match (state.machine, r.rtype) {
            (_, 0) => continue,
            (X64, 1) | (ARM64, 14) => (true, false),
            (X64, 2) | (ARM64, 1) | (X86, 6) => (false, false),
            (X64 | X86, 11) | (ARM64, 8) => (false, true),
            (_, kind) => return Err(format!("{}: debug relocation type {kind} is not patched", object.name)),
        };
        let symbol = object.symbols.get(r.symbol.index()).ok_or_else(malformed)?;
        let section = usize::try_from(symbol.section_number).ok().and_then(|number| number.checked_sub(1));
        let external = symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL;
        let body = layout.actual.get(r.symbol.index()).copied().filter(|&rva| rva != NO_RVA);
        let value = if let Some(start) = section.and_then(|section| starts.get(&section)) {
            start + u64::from(symbol.value)
        } else if section.is_some() && body.is_none() && !external {
            // It describes a copy this link leaves out.
            let range = matches!(base(name), b".debug_ranges");
            let how = gnu.then_some(if range { Erased::Range } else { Erased::Zero });
            discarded::clear(bytes, r.virtual_address as usize, state.machine, r.rtype, how, true, 0, &mut Vec::new())
                .map_err(|_| malformed())?;
            continue;
        } else {
            let Some(target) = bald_pe_incr_emit::debug_target(state, object, layout, r.symbol) else {
                if section.is_some() {
                    continue;
                }
                return Err(format!(
                    "{} describes `{}`, which the image does not define",
                    object.name,
                    String::from_utf8_lossy(object.symbol_name(&symbol))
                ));
            };
            if offset {
                let out = target.out().filter(|_| !target.absolute()).ok_or("a debug offset has no section")?;
                target.rva - state.outputs[out.index()].rva
            } else if target.absolute() {
                target.rva
            } else {
                target.rva + state.image_base
            }
        };
        let at = r.virtual_address as usize;
        if wide {
            let field = bytes.get_mut(at..at + 8).ok_or_else(malformed)?;
            let sum = Le::get_at::<u64>(field, 0).wrapping_add(value);
            field.copy_from_slice(&sum.to_le_bytes());
        } else {
            let field = bytes.get_mut(at..at + 4).ok_or_else(malformed)?;
            let sum = Le::get_at::<u32>(field, 0).wrapping_add(value as u32);
            field.copy_from_slice(&sum.to_le_bytes());
        }
    }
    Ok(())
}

/// A code edit need not change its DWARF. Try the old offsets as a group,
/// since one section can refer to another. Compare after relocation so
/// even an unchanged input must still describe the right addresses.
fn unchanged(
    state: &State<'_>,
    object: &CoffObject<'_>,
    layout: &Layout,
    sections: &[usize],
    old: &[SectionState],
    image: &Image<'_>,
    gnu: bool,
) -> Result<bool, String> {
    if sections.len() != old.len() || !layout.thunks.is_empty() {
        return Ok(false);
    }
    let mut starts = rustc_hash::FxHashMap::default();
    for (&si, slot) in sections.iter().zip(old) {
        let out = &state.outputs[slot.out as usize];
        let header = &object.sections[si];
        let align = bald_coff_types::align_of_characteristics(header.characteristics);
        if out.rva == 0
            || out.name != base(object.section_name_at(si))
            || slot.len != u64::from(header.size_of_raw_data)
            || slot.capacity != slot.len
            || !slot.off.is_multiple_of(align.max(1))
            || slot.off.checked_add(slot.len).is_none_or(|end| end > out.size)
        {
            return Ok(false);
        }
        starts.insert(si, slot.off);
    }
    for (&si, slot) in sections.iter().zip(old) {
        let mut bytes = std::borrow::Cow::Borrowed(object.section_data(&object.sections[si]));
        if object.relocs(si).len() != 0 {
            relocate(state, object, layout, si, bytes.to_mut(), &starts, gnu)?;
        }
        let out = &state.outputs[slot.out as usize];
        let at = usize::try_from(out.file_off + slot.off).map_err(|_| "a debug offset exceeds the image")?;
        if bytes.len() as u64 != slot.len || image.read(at, bytes.len()).as_deref() != Some(bytes.as_ref()) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Rewrite the image's debug sections for `objects`, laid out as `layouts`,
/// and record their new contributions. `moved`: the patch moved something of
/// an object it does not lay out, whose debug information names the old place.
/// Runs after every loaded section has its final header, and before the
/// symbol table is written behind the sections.
#[expect(clippy::too_many_arguments, reason = "the parallel-work token beside the patch's tables")]
pub fn rewrite(
    par: &bald_par::Par,
    state: &mut State<'_>,
    Old(mut old): Old,
    objects: Objects<'_, '_>,
    layouts: &mut [Layout],
    headers: &Headers,
    moved: bool,
    image: &mut Image<'_>,
) -> Result<(), String> {
    // An image that dropped its inputs' DWARF has none to keep up.
    if !state.keeps_dwarf {
        return Ok(());
    }
    let mut sections: Vec<Vec<usize>> =
        objects.iter().zip(&*layouts).map(|((_, object), layout)| kept(object, layout)).collect::<Result<_, _>>()?;
    if old.iter().all(Vec::is_empty) && sections.iter().all(Vec::is_empty) {
        return Ok(());
    }
    if moved {
        return Err("the patch moved what an unchanged object's debug information may describe".into());
    }
    if let Some(out) = state.outputs.iter().find(|out| out.rva != 0 && is_dwarf(&out.name) && !supported(&out.name)) {
        return Err(format!("the image's {} would describe old units", String::from_utf8_lossy(&out.name)));
    }
    for ((object, layout), old) in objects.iter().zip(&*layouts).zip(&old) {
        if !old.is_empty() && keeps_lost_copy(par, state, object, layout)? {
            return Err(format!("{} gave up a COMDAT copy, which another object describes", object.1.name));
        }
    }
    // Tables rebuilt before this can have resized or dropped `.reloc`.
    let first = headers.sections.first().ok_or("no section headers")?.at;
    let live = image.read(0, first + headers.sections.len() * 40).ok_or("the headers are unreadable")?.into_owned();
    let live = Headers::parse(&live).ok_or("the headers are unreadable")?;
    let tail = tail::Tail::find(&state.outputs, &live)?;
    let gnu = gnu(headers, image);
    for (k, (_, object)) in objects.iter().enumerate() {
        if !old[k].is_empty() && unchanged(state, object, &layouts[k], &sections[k], &old[k], image, gnu)? {
            layouts[k].detail.sections.append(&mut old[k]);
            sections[k].clear();
        }
    }
    if old.iter().all(Vec::is_empty) && sections.iter().all(Vec::is_empty) {
        return Ok(());
    }
    let output = |name: &[u8]| {
        (state.outputs.iter().position(|out| out.rva != 0 && out.name == name))
            .ok_or_else(|| format!("the image has no {} to add to", String::from_utf8_lossy(name)))
    };
    let mut sizes: Vec<u64> = state.outputs.iter().map(|out| out.size).collect();
    // Bytes to write once the sections have their places: output, offset.
    let mut writes: Vec<(usize, u64, Vec<u8>)> = Vec::new();
    let described: Vec<bool> = (objects.iter().zip(&sections))
        .map(|((_, object), own)| {
            [b".debug_info".as_slice(), b".debug_line"]
                .iter()
                .all(|name| own.iter().any(|&si| object.section_name_at(si) == *name))
        })
        .collect();
    let emptied =
        |s: &&SectionState| s.capacity != 0 && EMPTIED.contains(&state.outputs[s.out as usize].name.as_slice());
    let jumped = layouts.iter().zip(&described).any(|(layout, &described)| described && !layout.thunks.is_empty());
    // One abbreviation table serves every emptied unit and jump. Its place is
    // the record's `cursor`, less one, which no debug section has otherwise.
    let mut table = 0;
    let mut table_at = None;
    if jumped || old.iter().flatten().any(|s| emptied(&s)) {
        let out = output(b".debug_abbrev")?;
        table = match state.outputs[out].cursor {
            0 => {
                writes.push((out, sizes[out], EMPTY_ABBREVIATIONS.to_vec()));
                sizes[out] += EMPTY_ABBREVIATIONS.len() as u64;
                state.outputs[out].size
            }
            at => at - 1,
        };
        table_at = Some((out, table + 1));
    }
    let table = u32::try_from(table).map_err(|_| "debug information exceeds 4 GiB")?;
    let width = if state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 { Width::Four } else { Width::Eight };
    for slot in old.iter().flatten().filter(emptied) {
        let out = &state.outputs[slot.out as usize];
        let mut bytes = (slot.off + slot.capacity <= out.size)
            .then(|| image.read((out.file_off + slot.off) as usize, slot.capacity as usize))
            .flatten()
            .ok_or("an old debug contribution is outside the image")?
            .into_owned();
        bald_dwarf_retire::empty(&out.name, &mut bytes, table, width)?;
        writes.push((slot.out as usize, slot.off, bytes));
    }
    let mut recorded: Vec<Vec<SectionState>> = Vec::with_capacity(objects.len());
    for (k, (_, object)) in objects.iter().enumerate() {
        let layout = &layouts[k];
        let (mut starts, mut slots) = (rustc_hash::FxHashMap::default(), Vec::new());
        let mut add = |out: usize, align: u64, size: u64| {
            let off = sizes[out].next_multiple_of(align.max(1));
            sizes[out] = off + size;
            let key = format!("\0dwarf\0{}", slots.len()).into_bytes();
            slots.push(SectionState { key, out: out as u32, off, len: size, capacity: size });
            off
        };
        for &si in &sections[k] {
            let header = &object.sections[si];
            let out = output(base(object.section_name_at(si)))?;
            let align = bald_coff_types::align_of_characteristics(header.characteristics);
            starts.insert(si, add(out, align, u64::from(header.size_of_raw_data)));
        }
        for &si in &sections[k] {
            let mut bytes = object.section_data(&object.sections[si]).to_vec();
            relocate(state, object, layout, si, &mut bytes, &starts, gnu)?;
            writes.push((output(base(object.section_name_at(si)))?, starts[&si], bytes));
        }
        if described[k] && !layout.thunks.is_empty() {
            let (info, line) = (output(b".debug_info")?, output(b".debug_line")?);
            let size = state.jump_len() as u8;
            let (mut units, mut tables) = (Vec::new(), Vec::new());
            for &(at, _) in &layout.thunks {
                let lines = u32::try_from(sizes_of(&tables)).map_err(|_| "debug information exceeds 4 GiB")?;
                units.push((at + state.image_base, lines));
                tables.push(jumps::lines(at + state.image_base, size, width));
            }
            let tables = tables.concat();
            let start = add(line, 1, tables.len() as u64);
            let units: Vec<u8> = units
                .into_iter()
                .flat_map(|(at, lines)| jumps::unit(at, size, table, (start as u32).wrapping_add(lines), width))
                .collect();
            let at = add(info, 1, units.len() as u64);
            writes.push((line, start, tables));
            writes.push((info, at, units));
        }
        recorded.push(slots);
    }
    for (output, &size) in state.outputs.iter_mut().zip(&sizes).filter(|(output, size)| output.size != **size) {
        // The record's `reserve` starts at what the full link made of it.
        if output.reserve.0 == 0 {
            output.reserve.0 = output.size;
        }
        if size > output.reserve.0.saturating_mul(3).saturating_add(GROWTH) {
            let name = String::from_utf8_lossy(&output.name);
            return Err(format!("{name} has grown to what a full link makes small again"));
        }
    }
    if let Some((out, at)) = table_at {
        state.outputs[out].cursor = at;
    }
    tail.lay_out(&mut state.outputs, &sizes, &live, image)?;
    for (out, off, bytes) in writes {
        image.write((state.outputs[out].file_off + off) as usize, &bytes)?;
    }
    for (layout, slots) in layouts.iter_mut().zip(recorded) {
        layout.detail.sections.extend(slots);
    }
    Ok(())
}

fn sizes_of(tables: &[Vec<u8>]) -> usize {
    tables.iter().map(Vec::len).sum()
}

/// Whether a static symbol's name is one that `named_jumps` gives.
pub fn names_jump(name: &[u8]) -> bool {
    name.starts_with(jumps::THUNK) || name.strip_prefix(b"_").is_some_and(|name| name.starts_with(jumps::THUNK))
}

/// Names for the jumps that `layout`'s moved functions leave in an image
/// with debug information, and their places. Without one, a debugger takes a
/// jump for part of the function before it.
pub fn named_jumps(state: &State<'_>, object: &CoffObject<'_>, layout: &Layout) -> Vec<(Vec<u8>, u64)> {
    if !state.keeps_dwarf || layout.thunks.is_empty() {
        return Vec::new();
    }
    // i386 C names have an underscore that debuggers drop.
    let lead: &[u8] = if state.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386 { b"_" } else { b"" };
    let external = bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
    let moved = object.symbols.iter().enumerate().filter(|(index, symbol)| {
        symbol.section_number > 0
            && symbol.storage_class == external
            && layout.thunks.contains(&(layout.public[*index], layout.actual[*index]))
    });
    moved
        .map(|(index, symbol)| {
            let name = object.symbol_name(&symbol);
            let name = jumps::name(name.strip_prefix(lead).unwrap_or(name));
            ([lead, &name].concat(), layout.public[index])
        })
        .filter(|(name, _)| names_jump(name))
        .collect()
}
