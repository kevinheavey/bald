//! Live and discarded relocation references used by undefined-symbol diagnostics.
pub mod candidates;
use bald_elf_abi::Rela;
use bald_elf_types::{SHF_ALLOC, SHF_EXCLUDE};
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_reloc_records::Relocations;
use bald_undefined_references::Locations;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;

pub struct Inputs<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub file_globals: &'a [&'link mut [GlobalId]],
    pub globals: &'a [bald_resolve_types::Global<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub candidate: &'a [bool],
    pub script: Option<&'a bald_script_sections::Sections>,
    pub ld_lld: bool,
    pub need_dead: bool,
    pub debug: bald_layout_bin_names::DebugOutput,
}

pub type References = (FxHashMap<GlobalId, usize>, FxHashSet<GlobalId>, FxHashMap<GlobalId, Locations>);

/// One file's live references as (candidate, section, offset), and its discarded ones.
type FileReferences = (Vec<(GlobalId, usize, u64)>, Vec<GlobalId>);

pub fn collect(par: &bald_par::Par, inputs: Inputs<'_, '_>) -> References {
    let has_discarded = inputs.discarded.iter().any(Option::is_some);
    let noload = inputs.script.filter(|script| bald_layout_script_flags::may_discard_relocations(script));
    let per_file: Vec<FileReferences> = par
        .iter(inputs.files)
        .enumerate()
        .map(|(file, object)| file_references(&inputs, (has_discarded, noload), file, object))
        .collect();
    join(per_file, inputs.ld_lld)
}

/// The references of all files, in input order.
fn join(per_file: Vec<FileReferences>, ld_lld: bool) -> References {
    // Each referenced candidate's first referencing file.
    let mut referenced: FxHashMap<GlobalId, usize> = FxHashMap::default();
    let mut discarded_references: FxHashSet<GlobalId> = FxHashSet::default();
    let mut locations: FxHashMap<GlobalId, Locations> = FxHashMap::default();
    // As single-threaded lld and GNU ld list them: lld three references,
    // GNU ld five, then names a sixth.
    let limit = if ld_lld { 3 } else { 6 };
    for (file, (live, dead)) in per_file.into_iter().enumerate() {
        for (global, section, offset) in live {
            referenced.entry(global).or_insert(file);
            locations.entry(global).or_default().push((file, section, offset), limit);
        }
        // Aeneas does not translate `extend` on a set.
        for global in dead {
            discarded_references.insert(global);
        }
    }
    (referenced, discarded_references, locations)
}

fn file_references(
    inputs: &Inputs<'_, '_>,
    facts: (bool, Option<&bald_script_sections::Sections>),
    file: usize,
    object: &FileRef<'_>,
) -> FileReferences {
    let mut found = (Vec::new(), Vec::new());
    // A file whose symbol table names no candidate can't reference one.
    if !names_candidate(inputs.file_globals, inputs.candidate, file) {
        return found;
    }
    for section in 0..object.sections.len() {
        section_references(inputs, facts, (file, object), section, &mut found);
    }
    found
}

fn names_candidate(file_globals: &[&mut [GlobalId]], candidate: &[bool], file: usize) -> bool {
    file_globals[file].iter().any(|global| candidate[global.index()])
}

/// Whether the output's memory image does not get this section.
fn is_unallocated(
    inputs: &Inputs<'_, '_>,
    noload: Option<&bald_script_sections::Sections>,
    object: &FileRef<'_>,
    section: usize,
) -> bool {
    let header = &object.sections[section];
    if header.sh_flags & SHF_EXCLUDE != 0 {
        return true;
    }
    if header.sh_flags & SHF_ALLOC == 0 && (inputs.ld_lld || is_stripped(inputs, object, section)) {
        return true;
    }
    let Some(script) = noload else { return false };
    bald_layout_script_flags::input_relocations_discarded(
        script,
        object.origin.source(object.name),
        object.section_name(header),
        header.sh_flags,
    )
}

fn is_stripped(inputs: &Inputs<'_, '_>, object: &FileRef<'_>, section: usize) -> bool {
    let header = &object.sections[section];
    !bald_layout_bin_names::name_irrelevant_type(header.sh_type)
        && matches!(
            bald_layout_bin_names::section_disposition(
                header,
                object.section_name(header),
                inputs.debug,
                inputs.ld_lld
            ),
            bald_layout_bin_names::SectionDisposition::Dropped
        )
}

fn is_discarded(discarded: &[Option<Vec<bool>>], file: usize, section: usize) -> bool {
    let Some(Some(mask)) = discarded.get(file) else { return false };
    mask.get(section).copied().unwrap_or(false)
}

fn is_eh_frame(object: &FileRef<'_>, section: usize) -> bool {
    let name = object.section_name(&object.sections[section]);
    name == b".eh_frame" || name.starts_with(b".eh_frame.")
}

/// Whether this is an unwind table whose records all belong to discarded code.
fn all_records_dead(
    inputs: &Inputs<'_, '_>,
    file: usize,
    object: &FileRef<'_>,
    section: usize,
    relocations: &Relocations<'_>,
) -> bool {
    if !is_eh_frame(object, section) {
        return false;
    }
    let ranges = bald_eh_frame_live::collected_ranges(object, section, relocations, |symbol| {
        let id = FileId::from_usize_unchecked(file);
        let target = bald_eh_frame_policy::section_target_from(
            inputs.files,
            inputs.globals,
            inputs.file_globals,
            id,
            symbol as u32,
        );
        let Some((target, _)) = target else { return false };
        is_discarded(inputs.discarded, target.file().index(), target.section().index())
    });
    let Ok(bytes) = object.section_bytes(section) else { return false };
    bald_eh_frame_live::all_records_dead(bytes, &ranges)
}

/// The unwind records of this section that LLD drops with their code.
fn lld_dead_records(
    inputs: &Inputs<'_, '_>,
    file: usize,
    object: &FileRef<'_>,
    section: usize,
    relocations: &Relocations<'_>,
) -> Vec<Range<u64>> {
    bald_eh_frame_live::dead_ranges(object, section, relocations, |symbol| {
        bald_eh_frame_policy::dead_target(
            inputs.files,
            inputs.globals,
            inputs.file_globals,
            FileId::from_usize_unchecked(file),
            symbol as u32,
            true,
            |target| is_discarded(inputs.discarded, target.file().index(), target.section().index()),
        )
    })
}

fn section_references(
    inputs: &Inputs<'_, '_>,
    (has_discarded, noload): (bool, Option<&bald_script_sections::Sections>),
    (file, object): (usize, &FileRef<'_>),
    section: usize,
    found: &mut FileReferences,
) {
    // Discarded references only excuse a hidden or protected candidate, and
    // only non-allocated sections (debug information above all) hold most
    // relocations of a debug link. Skip those unless one can matter.
    let unallocated = is_unallocated(inputs, noload, object, section);
    if unallocated && !inputs.need_dead {
        return;
    }
    let discarded = unallocated || is_discarded(inputs.discarded, file, section);
    let Ok(relocations) = object.relas_for(section) else { return };
    relocated_references(inputs, (file, object), (section, discarded, has_discarded), relocations, found);
}

fn relocated_references(
    inputs: &Inputs<'_, '_>,
    (file, object): (usize, &FileRef<'_>),
    (section, discarded, has_discarded): (usize, bool, bool),
    relocations: &Relocations<'_>,
    (live, dead_references): &mut FileReferences,
) {
    let dead = discarded || has_discarded && all_records_dead(inputs, file, object, section, relocations);
    let has_records = inputs.ld_lld && !dead && is_eh_frame(object, section);
    // LLD reads .eh_frame record by record and passes over NONE relocations.
    let passes_none = inputs.ld_lld && object.section_name(&object.sections[section]) == b".eh_frame";
    let mut records = None;
    for relocation in relocations {
        if passes_none && relocation.rtype() == 0 {
            continue;
        }
        let Some(global) = candidate_of(inputs, file, object, &relocation) else { continue };
        if has_records && records.is_none() {
            records = Some(lld_dead_records(inputs, file, object, section, relocations));
        }
        if dead || in_dead_record(&records, relocation.r_offset) {
            dead_references.push(global);
        } else {
            live.push((global, section, relocation.r_offset));
        }
    }
}

fn in_dead_record(records: &Option<Vec<Range<u64>>>, offset: u64) -> bool {
    let Some(ranges) = records else { return false };
    let at = ranges.partition_point(|range| range.end <= offset);
    ranges.get(at).is_some_and(|range| range.contains(&offset))
}

/// The candidate that a relocation names.
fn candidate_of(inputs: &Inputs<'_, '_>, file: usize, object: &FileRef<'_>, relocation: &Rela) -> Option<GlobalId> {
    let symbol = bald_input_types::SymbolId::from_u32(relocation.sym()).index();
    // LLD 23 accepts an undefined symbol named only by a NONE relocation on
    // ARM alone, for exidx's `__aeabi_unwind_cpp_pr0` marker.
    if symbol < object.first_global
        || inputs.ld_lld && object.e_machine == bald_elf_types::EM_ARM && relocation.rtype() == 0
    {
        return None;
    }
    let global = global_of(inputs.file_globals, file, symbol - object.first_global)?;
    if inputs.candidate[global.index()] { Some(global) } else { None }
}

fn global_of(file_globals: &[&mut [GlobalId]], file: usize, symbol: usize) -> Option<GlobalId> {
    file_globals[file].get(symbol).copied()
}
