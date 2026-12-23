use bald_macho_atoms::Folds;

use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, Naming, ObjectId, SymbolId};
use bald_macho_input::MachoObject;
use bald_macho_live_state::LiveSections;
use bald_macho_names::{NameTable, ObjectNames};
use bald_macho_read::pairs::paired_relocations;
use bald_par::{Par, ParIteratorExt};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};

/// Each external name's definition as resolution will choose it, with
/// whether it is weak: the first strong one, else the first weak one.
fn chosen_definitions(
    objects: &[MachoObject],
    object_names: &ObjectNames,
    name_count: usize,
) -> Vec<Option<(AtomId, bool)>> {
    chosen_symbols(objects, object_names, name_count, |atom, _, _| atom)
}

/// [`chosen_definitions`], each described by `describe`, given its atom,
/// its object and its symbol.
fn chosen_symbols<T: Copy>(
    objects: &[MachoObject],
    object_names: &ObjectNames,
    name_count: usize,
    describe: impl Fn(AtomId, &MachoObject, usize) -> T,
) -> Vec<Option<(T, bool)>> {
    let mut chosen: Vec<Option<(T, bool)>> = vec![None; name_count];
    for (object_index, object) in objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab()
                || !symbol.is_ext()
                || !symbol.is_defined_sect()
                || object.is_lto_weak_loser(symbol_index)
            {
                continue;
            }
            let name = object_names.get(InputSymbolId::new(
                ObjectId::from_usize_unchecked(object_index),
                SymbolId::from_usize_unchecked(symbol_index),
            ));
            let atom = AtomId::from_indices_unchecked(object_index, object.sym_sect[symbol_index].index());
            let weak = symbol.is_weak_def();
            match chosen.get(name.index()).copied().flatten() {
                None => chosen[name.index()] = Some((describe(atom, object, symbol_index), weak)),
                Some((_, true)) if !weak => {
                    chosen[name.index()] = Some((describe(atom, object, symbol_index), weak));
                }
                Some(_) => {}
            }
        }
    }
    chosen
}

pub fn coalesce_with_aliases(
    par: &bald_par::Par,
    objects: &[MachoObject],
    names: &NameTable,
    object_names: &ObjectNames,
    aliases: &[(String, String)],
) -> Option<LiveSections> {
    // Only an external weak definition can lose an atom here. Ordinary
    // objects need neither the global winner table nor per-atom liveness.
    if !objects.iter().any(|object| {
        object
            .symbols
            .iter()
            .any(|symbol| symbol.is_weak_def() && symbol.is_ext() && symbol.is_defined_sect() && !symbol.is_stab())
    }) {
        return None;
    }
    let mut definitions = chosen_definitions(objects, object_names, names.len());
    for _ in 0..aliases.len() {
        let mut changed = false;
        for (real, alias) in aliases {
            let Some((real, alias)) = names.find(real.as_bytes()).zip(names.find(alias.as_bytes())) else {
                continue;
            };
            let Some(target) = definitions[real.index()] else {
                continue;
            };
            if definitions[alias.index()] != Some(target) {
                definitions[alias.index()] = Some(target);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let rows: Vec<Vec<bool>> = {
        (par.iter(objects).enumerate())
            .map(|(object_index, object)| coalesced_row(object, object_index, &definitions, object_names))
            .collect()
    };
    rows.iter().any(|row| row.contains(&false)).then(|| LiveSections::from_rows(&rows))
}

/// One object's atoms: false for an unchosen weak copy nothing else in
/// the object reaches.
fn coalesced_row(
    object: &MachoObject,
    object_index: usize,
    definitions: &[Option<(AtomId, bool)>],
    object_names: &ObjectNames,
) -> Vec<bool> {
    // Marked: named only by unchosen weak copies.
    let mut state = vec![Naming::Unnamed; object.sections.len()];
    for (index, symbol) in object.symbols.iter().enumerate() {
        if symbol.is_stab() || !symbol.is_defined_sect() {
            continue;
        }
        let atom = object.sym_sect[index].index();
        let Some(slot) = state.get_mut(atom) else {
            continue;
        };
        let unchosen = symbol.is_ext() && symbol.is_weak_def() && {
            let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, index));
            definitions
                .get(name.index())
                .copied()
                .flatten()
                .is_some_and(|(chosen, _)| chosen != AtomId::from_indices_unchecked(object_index, atom))
        };
        let label = !symbol.is_ext() && object.sym_name(symbol).starts_with(b"l") && !object.is_lto_weak_anchor(index);
        if unchosen || !label {
            slot.note(unchosen);
        }
    }
    let mut live: Vec<bool> = state.iter().map(|state| !state.only_marked()).collect();
    if live.iter().all(|&live| live) {
        return live;
    }
    // Keep a copy that a kept atom reaches other than by name. Unwind
    // records describe the copy they sit beside, and go with it; debug
    // sections are not linked, and name every function they describe.
    let mut pending = Vec::new();
    // Visit initial survivors without putting the ordinary all-live population
    // in a queue. Only copies newly reached by a local edge need another pass.
    let initial = live.clone();
    let mut roots = initial.iter().enumerate().filter_map(|(atom, &kept)| kept.then_some(atom));
    while let Some(atom) = pending.pop().or_else(|| roots.next()) {
        let section = &object.sections[atom];
        if section.in_segment(bald_macho_types::Segment::Dwarf)
            || (section.is_section(bald_macho_types::SectionKind::CompactUnwind)
                || section.is_section(bald_macho_types::SectionKind::EhFrame))
        {
            continue;
        }
        for paired in paired_relocations(&section.relocs, object.cputype) {
            let reloc = &paired.reloc;
            let target = if reloc.is_extern() {
                let symbol_id = SymbolId::from_raw(reloc.symbolnum());
                object
                    .symbols
                    .get(symbol_id.index())
                    .filter(|symbol| symbol.is_defined_sect() && !symbol.is_ext())
                    .map(|_| object.sym_sect[symbol_id.index()].index())
            } else {
                InputSectionId::from_macho_ordinal(reloc.symbolnum()).map(|id| id.index())
            };
            if let Some(target) = target.filter(|&target| target < live.len() && !live[target]) {
                live[target] = true;
                pending.push(target);
            }
        }
    }
    live
}

/// Merge every input's 8-byte `__objc_imageinfo` record into the first, as
/// ld64.lld does, final link or `-r`: the output has one record whose
/// class-properties flag (0x40) needs every input to set it, and whose
/// Swift ABI version (bits 8-15) is the one the Swift inputs agree on. As in
/// ld64, the arm64e signed-class_ro flag (0x10) is kept when every input sets
/// it (the runtime drops that enforcement for the whole process when an image
/// lacks it), so is the simulator flag (0x20), and bits 16-31 keep the oldest Swift language version.
pub fn merge_objc_image_info(
    objects: &mut [MachoObject],
    output_segment: Option<&str>,
    warn: &mut impl FnMut(String),
) -> Result<(), String> {
    const HAS_CATEGORY_CLASS_PROPERTIES: u32 = 1 << 6;
    const SIGNED_CLASS_RO: u32 = 1 << 4;
    const IS_SIMULATED: u32 = 1 << 5;
    let mut records = Vec::new();
    let mut collision = None;
    for (object_index, object) in objects.iter().enumerate() {
        for (section_index, section) in object.sections.iter().enumerate() {
            if section.is_section(bald_macho_types::SectionKind::ObjcImageInfo) {
                if section.segname == "__DATA" {
                    records.push((object_index, section_index));
                } else if Some(section.segname.as_str()) == output_segment {
                    collision.get_or_insert(object_index);
                }
            }
        }
    }
    if records.is_empty() {
        return Ok(());
    }
    if let Some(object) = collision {
        return Err(format!(
            "section from {} conflicts with synthetic section {},__objc_imageinfo",
            objects[object].name,
            output_segment.unwrap_or_default(),
        ));
    }
    let mut properties = true;
    let mut simulated = true;
    let mut signed: Option<(bool, usize)> = None;
    let mut language = 0u32;
    let mut swift: Option<(u32, usize)> = None;
    for &(object_index, section_index) in &records {
        let object = &objects[object_index];
        let bytes = object.section_bytes(&object.sections[section_index]);
        let flags = if bytes.len() < 8 {
            warn(format!("{}: invalid __objc_imageinfo size", object.name));
            0
        } else if bytes[..4] != [0; 4] {
            warn(format!("{}: invalid __objc_imageinfo version", object.name));
            0
        } else {
            u32::from_le_bytes(bytes[4..8].try_into().unwrap_or_default())
        };
        properties &= flags & HAS_CATEGORY_CLASS_PROPERTIES != 0;
        simulated &= flags & IS_SIMULATED != 0;
        let has_signed = flags & SIGNED_CLASS_RO != 0;
        match signed {
            None => signed = Some((has_signed, object_index)),
            Some((first, first_object)) if first != has_signed => {
                warn(format!(
                    "{} was{} built with class_ro_t pointer signing enabled, but {} was{}",
                    object.name,
                    if has_signed { "" } else { " not" },
                    objects[first_object].name,
                    if first { "" } else { " not" },
                ));
                signed = Some((false, first_object));
            }
            Some(_) => {}
        }
        let file_language = flags >> 16;
        if file_language != 0 && (language == 0 || file_language < language) {
            language = file_language;
        }
        let version = (flags >> 8) & 0xff;
        match swift {
            _ if version == 0 => {}
            Some((first, first_object)) if first != version => {
                return Err(format!(
                    "Swift version mismatch: {} has version {} but {} has version {}",
                    objects[first_object].name,
                    swift_version_name(first),
                    object.name,
                    swift_version_name(version)
                ));
            }
            Some(_) => {}
            None => swift = Some((version, object_index)),
        }
    }
    let properties = if properties { HAS_CATEGORY_CLASS_PROPERTIES } else { 0 };
    let signed = if signed.is_some_and(|(signed, _)| signed) { SIGNED_CLASS_RO } else { 0 };
    let simulated = if simulated { IS_SIMULATED } else { 0 };
    let flags = properties | signed | simulated | swift.map_or(0, |(version, _)| version << 8) | language << 16;
    for (position, &(object_index, section_index)) in records.iter().enumerate() {
        let section = &mut objects[object_index].sections[section_index];
        section.flags = 0;
        if position == 0 {
            let mut record = vec![0; 8];
            record[4..].copy_from_slice(&flags.to_le_bytes());
            section.size = 8;
            section.extras_mut().rewritten = Some(record);
        } else {
            section.size = 0;
            section.extras_mut().rewritten = Some(Vec::new());
            // An earlier `-r` leaves the labels of records it emptied at the
            // end of the one it kept. Written past an emptied record, they
            // would leave the merged section.
            if output_segment.is_none() {
                let start = section.addr;
                let object = &mut objects[object_index];
                for (symbol, home) in object.symbols.iter_mut().zip(&object.sym_sect) {
                    if home.index() == section_index && symbol.is_defined_sect() {
                        symbol.n_value = start;
                    }
                }
            }
        }
    }
    Ok(())
}

/// A Swift ABI version as lld names it in a mismatch.
fn swift_version_name(version: u32) -> String {
    match version {
        1 => "1.0".into(),
        2 => "1.1".into(),
        3 => "2.0".into(),
        4 => "3.0".into(),
        5 => "4.0".into(),
        _ => format!("0x{version:x}"),
    }
}

/// Losing weak atoms and the selected atom each folds onto, sorted.
#[derive(Default)]
pub struct WeakFolds {
    pub folds: Vec<(AtomId, AtomId)>,
    /// How far into the selected atom the selected definition lies, for the
    /// losing atoms where it does not begin that atom: its object has no
    /// subsections, or was not split.
    pub offsets: Vec<(AtomId, u64)>,
}

/// Losing weak atoms share the selected definition's place, including local labels.
pub fn weak_folds(par: &Par, objects: &[MachoObject], names: &NameTable, object_names: &ObjectNames) -> WeakFolds {
    // Only local references can keep a losing body independently of its name.
    // Ordinary weak-only objects need no placement map or second winner table.
    // Each object's row only reads that object, so the rows build in parallel.
    let needed: Vec<Vec<bool>> = par
        .iter(objects)
        .map_par(|par, object| {
            let mut weak = vec![false; object.sections.len()];
            for (si, symbol) in object.symbols.iter().enumerate() {
                if symbol.is_ext() && symbol.is_weak_def() && symbol.is_defined_sect() && !symbol.is_stab() {
                    let section = object.sym_sect[si].index();
                    if object.sections.get(section).is_some_and(|s| s.addr == symbol.n_value) {
                        weak[section] = true;
                    }
                }
            }
            let mut needed = vec![false; weak.len()];
            // Without a weak atom, nothing here can be needed.
            if !weak.contains(&true) {
                return needed;
            }
            for (si, symbol) in object.symbols.iter().enumerate() {
                if !symbol.is_ext()
                    && symbol.is_defined_sect()
                    && !symbol.is_stab()
                    && !object.sym_name(symbol).starts_with(b"l")
                {
                    let section = object.sym_sect[si].index();
                    if weak.get(section) == Some(&true) && object.sections[section].addr == symbol.n_value {
                        needed[section] = true;
                    }
                }
            }
            // What an extern relocation names to reach a weak atom locally.
            let local_weak: Vec<bool> = (object.symbols.iter().zip(&object.sym_sect))
                .map(|(s, section)| !s.is_ext() && s.is_defined_sect() && weak.get(section.index()) == Some(&true))
                .collect();
            // One object can hold most of a link's relocations: scan its
            // sections in parallel, for the few weak atoms they reach.
            let reached: Vec<usize> = (par.iter(&object.sections))
                .filter(|section| {
                    !section.in_segment(bald_macho_types::Segment::Dwarf)
                        && !(section.is_section(bald_macho_types::SectionKind::EhFrame)
                            || section.is_section(bald_macho_types::SectionKind::CompactUnwind))
                })
                .flat_map_iter(|section| {
                    paired_relocations(&section.relocs, object.cputype).filter_map(|paired| {
                        let relocation = &paired.reloc;
                        if relocation.is_extern() {
                            let symbol = relocation.symbolnum() as usize;
                            (local_weak.get(symbol) == Some(&true)).then(|| object.sym_sect[symbol].index())
                        } else if object.cputype == bald_macho_types::CPU_TYPE_ARM
                            && relocation.symbolnum() & bald_macho_types::ARM_NORMALIZED_SCATTERED != 0
                        {
                            // A scattered ARM entry names its target by input address.
                            let address = u64::from(section.reloc_value(paired.index) as u32);
                            object
                                .section_containing(address)
                                .map(|s| s.index())
                                .filter(|&t| weak.get(t) == Some(&true))
                        } else {
                            InputSectionId::from_macho_ordinal(relocation.symbolnum())
                                .map(|s| s.index())
                                .filter(|&t| weak.get(t) == Some(&true))
                        }
                    })
                })
                .collect();
            for target in reached {
                needed[target] = true;
            }
            needed
        })
        .collect();
    if !needed.iter().any(|row| row.contains(&true)) {
        return WeakFolds::default();
    }
    let within = |object: &MachoObject, si: usize| {
        (object.sections.get(object.sym_sect[si].index()))
            .map_or(0, |s| object.symbols[si].n_value.wrapping_sub(s.addr))
    };
    let definitions =
        chosen_symbols(objects, object_names, names.len(), |atom, object, symbol| (atom, within(object, symbol)));
    // Only an object with a needed atom contributes folds: each such object's
    // folds come from its own symbols, so they collect in parallel.
    let mut folds: Vec<(AtomId, AtomId, u64)> = (par.iter(objects).enumerate())
        .filter(|&(oi, _)| needed[oi].contains(&true))
        .flat_map_iter(|(oi, object)| {
            let mut folds = Vec::new();
            let mut independent = vec![false; object.sections.len()];
            for (si, symbol) in object.symbols.iter().enumerate() {
                // Another label inside the atom names code or data beyond the
                // copy (a section without subsections, or an `l` label): a
                // reference to it must not land at the winner plus its offset.
                if !symbol.is_stab() && symbol.is_defined_sect() && within(object, si) != 0 {
                    independent[object.sym_sect[si].index()] = true;
                }
                if symbol.is_stab() || !symbol.is_ext() || !symbol.is_defined_sect() {
                    continue;
                }
                let atom = AtomId::from_indices_unchecked(oi, object.sym_sect[si].index());
                let name = object_names.get(InputSymbolId::from_indices_unchecked(oi, si));
                if object.is_lto_weak_loser(si) {
                    independent[atom.section().index()] = true;
                }
                if let Some(((chosen, offset), _)) = definitions[name.index()] {
                    if chosen == atom {
                        independent[atom.section().index()] = true;
                    } else if symbol.is_weak_def() && needed[oi][atom.section().index()] {
                        folds.push((atom, chosen, offset));
                    }
                }
            }
            folds.retain(|&(atom, _, _)| !independent[atom.section().index()]);
            folds
        })
        .collect();
    folds.sort_unstable();
    folds.dedup();
    let offsets = folds.iter().filter(|fold| fold.2 != 0).map(|&(atom, _, offset)| (atom, offset)).collect();
    WeakFolds { folds: folds.into_iter().map(|(atom, chosen, _)| (atom, chosen)).collect(), offsets }
}

/// A folded atom is placed wherever its representative is, so a class
/// whose representative is not live (a discarded weak copy, or a dead
/// stripped atom) needs a live member to stand in for it, or every live
/// member would be left without an address.
pub fn rehome_folds(
    folds: &mut Folds,
    live: Option<&bald_macho_live_state::LiveSections>,
    weak_folds: &[(AtomId, AtomId)],
) {
    let selected = |atom: AtomId| weak_folds.binary_search_by_key(&atom, |&(from, _)| from).is_err();
    let is_live = |atom: AtomId| live.is_none_or(|live| live.get(atom).unwrap_or(true)) && selected(atom);
    let mut classes: rustc_hash::FxHashMap<AtomId, Vec<AtomId>> = Default::default();
    for (&atom, &representative) in folds.iter() {
        if !is_live(representative) {
            classes.entry(representative).or_default().push(atom);
        }
    }
    for (representative, mut members) in classes {
        members.sort_unstable();
        // Even an entirely stripped class must not fold a selected weak
        // definition back to its loser before weak coalescing redirects it.
        let stand_in = members
            .iter()
            .find(|&&atom| is_live(atom))
            .or_else(|| (!selected(representative)).then(|| members.iter().find(|&&atom| selected(atom))).flatten());
        let Some(&stand_in) = stand_in else {
            continue;
        };
        folds.remove(&stand_in);
        folds.insert(representative, stand_in);
        for atom in members {
            if atom != stand_in {
                folds.insert(atom, stand_in);
            }
        }
    }
}

#[cfg(test)]
mod tests;
