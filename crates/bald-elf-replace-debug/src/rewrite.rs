use crate::{EMPTY_ABBREVIATIONS, Resolved, empty_frames, empty_names, empty_ranges, empty_units, jumps, types};
use crate::{relocate, supported};
use bald_elf_replace_elf::{Writes, span};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan};
use bald_elf_replace_state::{Region, State};
use bald_elf_types::{PT_TLS, SHF_ALLOC, SHF_COMPRESSED, SHF_TLS, SHT_NOBITS, SHT_PROGBITS, STB_LOCAL};
use rustc_hash::{FxHashMap, FxHashSet};

use bald_elf_replace_state::EMPTIED as RECORDED;

/// An object's contributions to debug sections: section, offset in it, size.
pub type Contributions = Vec<(Vec<u8>, u64, u64)>;

/// Room a moved debug section has to grow, past three quarters of its size.
const SLACK: u64 = 1 << 18;
/// How far patches grow a debug section, past three times what the full link
/// made it. What they replace stays in the file until a full link leaves it
/// out: 80 edits of 16 `g++ -g` objects made 8 MiB of output 367.
const GROWTH: u64 = 8 << 20;
const OUT_OF_RANGE: &str = "a patch's debug units are out of range";

/// An output debug section a patch changes.
struct Output<'n> {
    name: &'n [u8],
    /// Its bytes now: file offset, size.
    from: (u64, u64),
    /// For a section the full link placed, the bytes free after it in the
    /// file: an `--incremental` link leaves room there.
    room: u64,
    /// Its size once the patch appended to it.
    size: u64,
    /// Its file offset after the patch.
    offset: u64,
}

fn lossy(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// The output section `name`, found or added.
fn output<'n>(
    outputs: &mut Vec<Output<'n>>,
    image: &Image<'_>,
    state: &State,
    name: &'n [u8],
) -> Result<usize, String> {
    if let Some(i) = outputs.iter().position(|o| o.name == name) {
        return Ok(i);
    }
    let (from, room) = match state.regions.iter().find(|r| r.name == name) {
        Some(region) => ((region.offset, region.size), 0),
        None => {
            let index = (image.elf.find(name)).ok_or_else(|| format!("the image has no {} to add to", lossy(name)))?;
            let section = image.elf.sections[index];
            if section.flags & SHF_COMPRESSED != 0 {
                return Err("compressed output debug sections need a full link".into());
            }
            let end = section.offset + section.size;
            // Up to the next thing in the file.
            let next = (image.elf.sections.iter())
                .filter(|s| s.kind != SHT_NOBITS && s.size != 0 && s.offset >= end)
                .map(|s| s.offset)
                .chain([image.elf.header.shoff].into_iter().filter(|&at| at >= end))
                .min()
                .unwrap_or(end);
            ((section.offset, section.size), next - end)
        }
    };
    outputs.push(Output { name, from, room, size: from.1, offset: from.0 });
    Ok(outputs.len() - 1)
}

/// Whether a patch describes the object laid out as `laid` afresh: one it
/// lays out again, and an unchanged object it adds sections to, whose old
/// units describe those as the full link dropped them (at no address).
fn described(old: &Old, laid: &bald_elf_replace_plan::Laid) -> bool {
    old.present.is_none() || laid.live.iter().any(|&live| live)
}

/// The debug contributions a patch empties: an object it does not describe
/// afresh keeps its own as they are. (The state records an object's others
/// too, where a quiet edit of it writes: `bald_elf_replace_again`.)
fn gone(old: &Old, described: bool) -> impl Iterator<Item = &(Vec<u8>, u64, u64)> {
    let all = if described { &old.debug[..] } else { &[][..] };
    all.iter().filter(|(name, _, _)| RECORDED.contains(&name.as_slice()))
}

/// Where the definition of `name` is, if the one object `k` has lost to it.
fn winner(plan: &Plan, k: usize, name: &[u8]) -> Option<u64> {
    if plan.defined[k].contains_key(name) {
        return None;
    }
    let laid = plan.defined.iter().find_map(|names| names.get(name)).map(|pinned| pinned.address);
    laid.or_else(|| plan.globals.get(name).map(|global| global.value))
}

/// Resolve a relocation in an appended debug contribution.
#[inline(always)]
fn resolve_symbol(
    object: &Object<'_>,
    old: &Old,
    (plan, k): (&Plan, usize),
    sections: &[usize],
    starts: &[(usize, u64)],
    s: usize,
) -> Result<Resolved, String> {
    let symbol = (object.symbols.get(s)).ok_or("a debug relocation names no symbol")?;
    let laid = &plan.objects[k];
    let section = symbol.shndx as usize;
    if symbol.in_section() {
        if let Some(j) = sections.iter().position(|&i| i == section) {
            return Ok(Resolved::Offset(starts[j].1 + symbol.value));
        }
        // The program uses another object's: a weak definition it overrides
        // is still placed, but is not the variable.
        if symbol.binding() != STB_LOCAL
            && let Some(address) = winner(plan, k, object.symbol_name(s))
        {
            return Ok(Resolved::Address(address));
        }
        // What an unchanged object has in the image stays where it is.
        if let Some(&address) = old.present.as_ref().and_then(|present| present.get(&section)) {
            return Ok(Resolved::Address(address + symbol.value));
        }
        // A section that stays folded is where its twin is, as a
        // full link describes it, though the patch writes none of it.
        let placed = |section| laid.live.get(section).copied().unwrap_or(false) || laid.verify.contains(&section);
        if let Some(address) = (laid.address.get(section).copied().flatten()).filter(|_| placed(section)) {
            return Ok(Resolved::Address(address + symbol.value));
        }
    }
    Ok(match laid.targets.get(s).copied().flatten() {
        Some(target) if symbol.binding() != STB_LOCAL && !target.weak_undefined => {
            Resolved::Address(target.pointer.unwrap_or(target.address))
        }
        _ => Resolved::Discarded,
    })
}

/// Where the image keeps another object's copy of each COMDAT section that it
/// has not of `object`: GNU ld has debug information of the dropped copy
/// describe the kept one if both are the same size. (LLD marks it dead.)
#[cold]
fn kept_copies(
    par: &bald_par::Par,
    image: &Image<'_>,
    object: &Object<'_>,
    laid: &bald_elf_replace_plan::Laid,
    plan: &Plan,
) -> FxHashMap<usize, u64> {
    let dropped = |&section: &usize| {
        let kind =
            object.elf.sections.get(section).map(|section| (section.kind, section.flags & (SHF_ALLOC | SHF_TLS)));
        kind == Some((SHT_PROGBITS, SHF_ALLOC)) && !laid.live.get(section).copied().unwrap_or(false)
    };
    let members = object.groups.iter().filter(|group| group.comdat).flat_map(|group| group.members.iter().copied());
    let dropped: FxHashSet<usize> = members.filter(dropped).collect();
    // A name of the whole section tells its copy, and its copy's size.
    let whole = |(i, symbol): (usize, &bald_elf_replace_elf::Symbol)| {
        let section = symbol.shndx as usize;
        let named = symbol.binding() != STB_LOCAL && symbol.in_section() && symbol.value == 0 && symbol.size != 0;
        (named && dropped.contains(&section) && object.elf.sections[section].size == symbol.size)
            .then(|| (section, object.symbol_name(i), symbol.size))
    };
    let whole: Vec<(usize, &[u8], u64)> = object.symbols.iter().enumerate().filter_map(whole).collect();
    let globals = image.globals(par, &whole.iter().map(|&(_, name, _)| name).collect());
    let moved: FxHashMap<u64, u64> = plan.thunks.iter().copied().collect();
    let kept = |(section, name, size): (usize, &[u8], u64)| {
        let address = if let Some(placed) = plan.defined.iter().find_map(|defined| defined.get(name)) {
            // The image's old copy is gone, also where only that one had the size.
            (placed.size == size).then_some(placed.address)?
        } else {
            let old = globals.get(name).and_then(Option::as_ref).filter(|old| old.in_section() && old.size == size)?;
            // An earlier patch can have left a jump there and moved the copy.
            let left = image.pinned.get(name).filter(|_| !moved.contains_key(&old.value));
            left.map_or(old.value, |&(_, body)| body)
        };
        Some((section, moved.get(&address).copied().unwrap_or(address)))
    };
    whole.into_iter().filter_map(kept).collect()
}

/// Leave out of each object's `sections` the type units of which the image or
/// an earlier object has a copy, and return them. A second one, before the compile unit whose
/// lines it shares, keeps `addr2line` from naming inlined functions.
fn drop_held_types<'n>(
    image: &Image<'_>,
    state: &State,
    objects: &[(&Object<'n>, &Old)],
    sections: &mut [Vec<usize>],
    outputs: &mut Vec<Output<'n>>,
) -> Result<Vec<Vec<usize>>, String> {
    let mut held = None;
    let mut dropped = vec![Vec::new(); objects.len()];
    for (((object, _), own), dropped) in objects.iter().zip(sections).zip(&mut dropped) {
        let units: Vec<(usize, u64)> =
            own.iter().filter_map(|&i| types::grouped(object, i).map(|signature| (i, signature))).collect();
        if units.is_empty() {
            continue;
        }
        if held.is_none() {
            let o = output(outputs, image, state, b".debug_info")?;
            let (offset, size) = outputs[o].from;
            let info = span(image.elf.data, offset, size).ok_or("the image's debug units are outside the file")?;
            held = Some(types::held(info)?);
        }
        let held = held.get_or_insert_default();
        dropped.extend(units.into_iter().filter(|&(_, signature)| !held.insert(signature)).map(|(i, _)| i));
        own.retain(|i| dropped.binary_search(i).is_err());
    }
    Ok(dropped)
}

/// Rewrite the image's debug sections for `objects`, laid out by `plan`.
/// Returns each object's new contributions, in its sections' order.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn rewrite(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &mut State,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    writes: &mut Writes,
    lld: bool,
    dead_reloc: &[(String, u64)],
) -> Result<Vec<Contributions>, String> {
    let afresh: Vec<bool> = objects.iter().zip(&plan.objects).map(|((_, old), laid)| described(old, laid)).collect();
    let mut sections: Vec<Vec<usize>> = Vec::with_capacity(objects.len());
    for ((object, _), &afresh) in objects.iter().zip(&afresh) {
        let mut own = Vec::new();
        for i in (0..object.elf.sections.len()).filter(|_| afresh) {
            let name = object.section_name(i);
            let section = object.elf.sections[i];
            // An allocated one (rustc's `.debug_gdb_scripts`) is laid out
            // as data.
            if !(name.starts_with(b".debug") || name.starts_with(b".zdebug"))
                || section.size == 0
                || section.kind == SHT_NOBITS
                || section.flags & SHF_ALLOC != 0
            {
                continue;
            }
            if !supported(name) || section.flags & SHF_COMPRESSED != 0 {
                return Err(format!("{} is not re-placed", lossy(name)));
            }
            own.push(i);
        }
        sections.push(own);
    }
    let emptied = objects.iter().zip(&afresh).any(|((_, old), &afresh)| gone(old, afresh).next().is_some());
    if !emptied && sections.iter().all(Vec::is_empty) {
        return Ok(vec![Vec::new(); objects.len()]);
    }
    if image.elf.find(b".debug_names").is_some() || image.elf.find(b".gdb_index").is_some() {
        return Err("the image's debug index would name old units".into());
    }
    // The jumps of the objects that have lines.
    let jumps: Vec<Vec<u64>> = (objects.iter().zip(&sections).enumerate())
        .map(|(k, ((object, _), own))| {
            let has = |name: &[u8]| own.iter().any(|&i| object.section_name(i) == name);
            if has(b".debug_info") && has(b".debug_line") { jumps::of(plan, k) } else { Vec::new() }
        })
        .collect();
    let mut outputs = Vec::new();
    let dropped = drop_held_types(image, state, objects, &mut sections, &mut outputs)?;
    for ((_, old), &afresh) in objects.iter().zip(&afresh) {
        for (name, _, _) in gone(old, afresh) {
            output(&mut outputs, image, state, name)?;
        }
    }
    // Emptied units and jumps' share one abbreviation table, added once.
    let mut abbreviations = state.empty_abbreviations;
    let mut new_abbreviations = None;
    if (emptied || jumps.iter().any(|jumps| !jumps.is_empty())) && abbreviations.is_none() {
        let o = output(&mut outputs, image, state, b".debug_abbrev")?;
        abbreviations = Some(outputs[o].size);
        new_abbreviations = Some((o, outputs[o].size));
        outputs[o].size += EMPTY_ABBREVIATIONS.len() as u64;
    }
    // Each contribution's place: its output section, and offset there.
    let mut starts: Vec<Vec<(usize, u64)>> = Vec::with_capacity(objects.len());
    for ((object, _), own) in objects.iter().zip(&sections) {
        let mut placed = Vec::with_capacity(own.len());
        for &i in own {
            let o = output(&mut outputs, image, state, object.section_name(i))?;
            let section = object.elf.sections[i];
            let start = outputs[o].size.div_ceil(section.align.max(1)) * section.align.max(1);
            outputs[o].size = start + section.size;
            placed.push((o, start));
        }
        starts.push(placed);
    }
    // And each jump's unit and line table, the object's own.
    let jump_size = u8::try_from(image.thunk_size()).map_err(|_| "a jump is too long to describe")?;
    let mut jumped: Vec<[(usize, u64, Vec<u8>); 2]> = Vec::new();
    for jumps in &jumps {
        let (mut units, mut tables) = ((0, 0, Vec::new()), (0, 0, Vec::new()));
        if !jumps.is_empty() {
            let u = output(&mut outputs, image, state, b".debug_info")?;
            let t = output(&mut outputs, image, state, b".debug_line")?;
            (units.0, units.1, tables.0, tables.1) = (u, outputs[u].size, t, outputs[t].size);
            let abbreviations = u32::try_from(abbreviations.unwrap_or(0)).map_err(|_| OUT_OF_RANGE)?;
            for &at in jumps {
                let lines = u32::try_from(tables.1 + tables.2.len() as u64).map_err(|_| OUT_OF_RANGE)?;
                units.2.extend_from_slice(&jumps::unit(at, jump_size, abbreviations, lines));
                tables.2.append(&mut jumps::lines(at, jump_size));
            }
            outputs[u].size += units.2.len() as u64;
            outputs[t].size += tables.2.len() as u64;
        }
        jumped.push([units, tables]);
    }
    for output in &mut outputs {
        let region = state.regions.iter().find(|r| r.name == output.name);
        let existed = region.is_some();
        let first = region.map_or(output.from.1, |region| region.origin_size);
        if output.size > first.saturating_mul(3).saturating_add(GROWTH) {
            return Err(format!("{} has grown to what a full link makes small again", lossy(output.name)));
        }
        // Where the full link left room, the section grows where it is.
        if !existed && output.size <= output.from.1 + output.room {
            state.regions.push(Region {
                name: output.name.to_vec(),
                offset: output.from.0,
                size: output.size,
                capacity: output.from.1 + output.room,
                origin: output.from.0,
                origin_size: output.from.1,
            });
            continue;
        }
        // Each patch appends whole contributions: room for many, as a hole.
        let (offset, moved) = state.make_room(output.name, output.size, output.size / 2 + SLACK);
        if !existed && let Some(region) = state.regions.last_mut() {
            (region.origin, region.origin_size) = output.from;
        }
        if moved {
            writes.copy(
                bald_elf_replace_elf::OriginalOffset(output.from.0),
                bald_elf_replace_elf::OutputOffset(offset),
                output.from.1,
            );
        }
        output.offset = offset;
    }
    if let Some((o, at)) = new_abbreviations {
        writes.put(outputs[o].offset + at, EMPTY_ABBREVIATIONS.to_vec());
        state.empty_abbreviations = Some(at);
    }
    let abbreviations = u32::try_from(abbreviations.unwrap_or(0)).map_err(|_| OUT_OF_RANGE)?;
    for ((_, old), &afresh) in objects.iter().zip(&afresh) {
        for (name, at, size) in gone(old, afresh) {
            let o = output(&mut outputs, image, state, name)?;
            let (from, length) = outputs[o].from;
            if at + size > length {
                return Err("an old debug contribution is outside its section".into());
            }
            let mut bytes =
                span(image.elf.data, from + at, *size).ok_or("an old debug contribution is outside the file")?.to_vec();
            if name.as_slice() == b".debug_info" {
                empty_units(&mut bytes, abbreviations)?;
            } else if name.as_slice() == b".debug_aranges" {
                empty_ranges(&mut bytes)?;
            } else if name.as_slice() == b".debug_frame" {
                empty_frames(&mut bytes)?;
            } else {
                empty_names(&mut bytes)?;
            }
            writes.put(outputs[o].offset + at, bytes);
        }
    }
    let tls = (image.elf.segments.iter()).find(|s| s.kind == PT_TLS).map(|s| s.vaddr);
    let tls = plan.template.map(|template| template.start).or(tls);
    let mut recorded = Vec::with_capacity(objects.len());
    for (k, (object, old)) in objects.iter().enumerate() {
        let laid = &plan.objects[k];
        let kept = std::cell::OnceCell::new();
        let resolve = |s: usize| {
            let resolved = resolve_symbol(object, old, (plan, k), &sections[k], &starts[k], s)?;
            if lld || !matches!(resolved, Resolved::Discarded) {
                return Ok(resolved);
            }
            let symbol = object.symbols[s];
            let kept = kept.get_or_init(|| kept_copies(par, image, object, laid, plan));
            let copy = kept.get(&(symbol.shndx as usize)).filter(|_| symbol.in_section());
            Ok(copy.map_or(resolved, |copy| Resolved::Address(copy + symbol.value)))
        };
        let mut own = Vec::new();
        for (j, &i) in sections[k].iter().enumerate() {
            let (o, start) = starts[k][j];
            let mut bytes = (object.elf.bytes(i)).ok_or("a debug section is malformed")?.to_vec();
            relocate(par, object, i, &mut bytes, &resolve, tls, lld, dead_reloc)?;
            own.push((i, (object.section_name(i).to_vec(), start, bytes.len() as u64)));
            writes.put(outputs[o].offset + start, bytes);
        }
        // An edit in place finds a section by its rank among those of its
        // name: one left out is an empty contribution, which has no place.
        own.extend(dropped[k].iter().map(|&i| (i, (object.section_name(i).to_vec(), 0, 0))));
        own.sort_unstable_by_key(|&(i, _)| i);
        let mut own: Contributions = own.into_iter().map(|(_, contribution)| contribution).collect();
        // Last, as an edit in place counts the object's own sections.
        for (o, start, bytes) in std::mem::take(&mut jumped[k]) {
            if !bytes.is_empty() {
                own.push((outputs[o].name.to_vec(), start, bytes.len() as u64));
                writes.put(outputs[o].offset + start, bytes);
            }
        }
        recorded.push(own);
    }
    Ok(recorded)
}
