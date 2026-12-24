//! Live and discarded relocation references used by undefined-symbol diagnostics.
use bald_elf_types::{SHF_ALLOC, SHF_EXCLUDE};
use bald_input_types::{FileRef, GlobalId};
use bald_undefined_references::Locations;
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub struct Inputs<'a, 'link> {
    pub files: &'a [FileRef<'link>],
    pub file_globals: &'a [&'link mut [GlobalId]],
    pub globals: &'a [bald_resolve_types::Global<'link>],
    pub discarded: &'a [Option<Vec<bool>>],
    pub candidate: &'a [u8],
    pub script: Option<&'a bald_script_sections::Sections>,
    pub ld_lld: bool,
    pub need_dead: bool,
    pub debug: bald_layout_bin_names::DebugOutput,
}

pub type References = (FxHashMap<GlobalId, usize>, FxHashSet<GlobalId>, FxHashMap<GlobalId, Locations>);

pub fn collect(par: &bald_par::Par, inputs: Inputs<'_, '_>) -> References {
    // Discarded references only excuse a hidden or protected candidate, and
    // only non-allocated sections (debug information above all) hold most
    // relocations of a debug link. Skip those unless one can matter.
    let need_dead = inputs.need_dead;
    let has_discarded = inputs.discarded.iter().any(Option::is_some);
    let noload = inputs.script.filter(|script| bald_layout_script_flags::may_discard_relocations(script));
    let target_discarded = |target: bald_input_types::InputSectionId| {
        inputs
            .discarded
            .get(target.file().index())
            .and_then(Option::as_ref)
            .is_some_and(|mask| mask.get(target.section().index()).copied().unwrap_or(false))
    };
    type PerFile = (Vec<(GlobalId, usize, u64)>, Vec<GlobalId>);
    let per_file: Vec<PerFile> = {
        par.iter(inputs.files)
            .enumerate()
            .map(|(file_index, object)| {
                let (mut live, mut dead_refs) = (Vec::new(), Vec::new());
                // A file whose symbol table names no candidate can't reference one.
                if !inputs.file_globals[file_index].iter().any(|global| inputs.candidate[global.index()] != 0) {
                    return (live, dead_refs);
                }
                for section in 0..object.sections.len() {
                    let sh = &object.sections[section];
                    let stripped = sh.sh_flags & SHF_ALLOC == 0
                        && !bald_layout_bin_names::name_irrelevant_type(sh.sh_type)
                        && matches!(
                            bald_layout_bin_names::section_disposition(
                                sh,
                                object.section_name(sh),
                                inputs.debug,
                                inputs.ld_lld
                            ),
                            bald_layout_bin_names::SectionDisposition::Dropped
                        );
                    let unallocated = stripped
                        || sh.sh_flags & SHF_EXCLUDE != 0
                        || (inputs.ld_lld && sh.sh_flags & SHF_ALLOC == 0)
                        || noload.is_some_and(|script| {
                            bald_layout_script_flags::input_relocations_discarded(
                                script,
                                object.origin.source(object.name),
                                object.section_name(sh),
                                sh.sh_flags,
                            )
                        });
                    if unallocated && !need_dead {
                        continue;
                    }
                    let dead = unallocated || inputs.discarded[file_index].as_ref().is_some_and(|mask| mask[section]);
                    let Ok(relocations) = object.relas_for(section) else {
                        continue;
                    };
                    let dead = dead
                        || has_discarded && {
                            let name = object.section_name(sh);
                            if name != b".eh_frame" && !name.starts_with(b".eh_frame.") {
                                false
                            } else {
                                let ranges =
                                    bald_eh_frame_live::collected_ranges(object, section, relocations, |symbol| {
                                        bald_eh_frame_policy::section_target_from(
                                            inputs.files,
                                            inputs.globals,
                                            inputs.file_globals,
                                            bald_input_types::FileId::from_usize_unchecked(file_index),
                                            symbol as u32,
                                        )
                                        .is_some_and(|(target, _)| target_discarded(target))
                                    });
                                object
                                    .section_bytes(section)
                                    .is_ok_and(|bytes| bald_eh_frame_live::all_records_dead(bytes, &ranges))
                            }
                        };
                    // LLD 23 accepts an undefined symbol named only by a NONE
                    // relocation on ARM alone, for exidx's
                    // `__aeabi_unwind_cpp_pr0` marker.
                    let skip_none = inputs.ld_lld && object.e_machine == bald_elf_types::EM_ARM;
                    let mut lld_dead = None;
                    for relocation in relocations {
                        let symbol = bald_input_types::SymbolId::from_u32(relocation.sym()).index();
                        if symbol >= object.first_global
                            && !(skip_none && relocation.rtype() == 0)
                            && let Some(&global) = inputs.file_globals[file_index].get(symbol - object.first_global)
                            && match inputs.candidate[global.index()] {
                                0 => false,
                                1 => true,
                                _ => !object.symbols[symbol].is_undef(),
                            }
                        {
                            let dead_record = inputs.ld_lld && !dead && {
                                let name = object.section_name(sh);
                                if name == b".eh_frame" || name.starts_with(b".eh_frame.") {
                                    let ranges = lld_dead.get_or_insert_with(|| {
                                        bald_eh_frame_live::dead_ranges(object, section, relocations, |symbol| {
                                            bald_eh_frame_policy::dead_target(
                                                inputs.files,
                                                inputs.globals,
                                                inputs.file_globals,
                                                bald_input_types::FileId::from_usize_unchecked(file_index),
                                                symbol as u32,
                                                true,
                                                target_discarded,
                                            )
                                        })
                                    });
                                    let offset = relocation.r_offset;
                                    let at = ranges.partition_point(|range| range.end <= offset);
                                    ranges.get(at).is_some_and(|range| range.contains(&offset))
                                } else {
                                    false
                                }
                            };
                            if dead || dead_record {
                                dead_refs.push(global);
                            } else {
                                live.push((global, section, relocation.r_offset));
                            }
                        }
                    }
                }
                (live, dead_refs)
            })
            .collect()
    };
    // Each referenced candidate's first referencing file.
    let mut referenced: FxHashMap<GlobalId, usize> = FxHashMap::default();
    let mut discarded_references: FxHashSet<GlobalId> = FxHashSet::default();
    let mut locations: FxHashMap<GlobalId, Locations> = FxHashMap::default();
    for (file, (live, dead_refs)) in per_file.into_iter().enumerate() {
        for (global, section, offset) in live {
            referenced.entry(global).or_insert(file);
            // In input order, as single-threaded lld and GNU ld list them:
            // lld three references, GNU ld five, then names a sixth.
            let limit = if inputs.ld_lld { 3 } else { 6 };
            locations.entry(global).or_default().push((file, section, offset), limit);
        }
        discarded_references.extend(dead_refs);
    }
    (referenced, discarded_references, locations)
}
