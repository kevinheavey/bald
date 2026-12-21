use rayon::prelude::*;

use bald_input_types::{FileRef, GlobalId};
use bald_resolve_types::{Definition, Resolution};

/// Warn, as ld does, where a common symbol met another common symbol or was
/// overridden by a real definition. GNU also warns about incompatible metadata.
pub fn warn_common(
    par: &bald_par::Par,
    diagnostics: &bald_args_diagnostics::Diagnostics,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    (dsos, ranks): (&[bald_dynamic::SharedObject<'_>], bald_layout_dyn_demand::ranks::InputRanks<'_>),
    lld: bool,
    requested: bool,
) {
    if !resolution.has_common || (lld && !requested) {
        return;
    }
    let mut messages = Vec::new();
    if requested {
        let commons: Vec<GlobalId> = {
            let mut commons: Vec<GlobalId> = par
                .iter(files)
                .enumerate()
                .flat_map_iter(|(file, object)| {
                    let globals = &resolution.file_globals[file];
                    object.symbols[object.first_global.min(object.symbols.len())..]
                        .iter()
                        .zip(globals.iter())
                        .filter(|(symbol, _)| symbol.is_common())
                        .map(|(_, &global)| global)
                        .collect::<Vec<_>>()
                })
                .collect();
            par.sort_unstable(&mut commons);
            commons
        };
        let weak_definitions: rustc_hash::FxHashSet<GlobalId> = if lld {
            files
                .iter()
                .enumerate()
                .flat_map(|(file, object)| {
                    object.symbols[object.first_global.min(object.symbols.len())..]
                        .iter()
                        .zip(resolution.file_globals[file].iter())
                        .filter(|(symbol, _)| {
                            !symbol.is_undef() && !symbol.is_common() && symbol.binding() == bald_elf_types::STB_WEAK
                        })
                        .map(|(_, &id)| id)
                })
                .collect()
        } else {
            rustc_hash::FxHashSet::default()
        };
        for run in commons.chunk_by(|a, b| a == b) {
            let global = &resolution.globals[run[0].index()];
            let name = diagnostics.symbol(global.name());
            let dynamic = (!lld)
                .then(|| dsos.iter().find_map(|dso| dso.definition(global.name()).map(|sym| (*sym, dso))))
                .flatten();
            if matches!(global.def, Definition::Section(_) | Definition::Dynamic { .. })
                || dynamic.is_some()
                || weak_definitions.contains(&run[0])
            {
                messages.push((format!("common of `{name}' overridden by definition"), CommonWarning::Override));
            } else if run.len() > 1 {
                messages.push((format!("multiple common of `{name}'"), CommonWarning::Duplicate));
            }
        }
    }
    if !lld {
        // Only commons that meet a real definition need a history. A later
        // definition replaces the largest common seen up to that point.
        let mut overridden = rustc_hash::FxHashMap::default();
        for (file_index, object) in files.iter().enumerate() {
            for (symbol, &id) in object.symbols[object.first_global.min(object.symbols.len())..]
                .iter()
                .zip(resolution.file_globals[file_index].iter())
            {
                if !symbol.is_common() {
                    continue;
                }
                let global = &resolution.globals[id.index()];
                let definition = if let Definition::Section(def) = global.def {
                    let owner = files[def.file.index()];
                    let selected = &owner.symbols[def.sym.index()];
                    let alignment = owner.sym_real_section(def.sym.index()).map_or(0, |sec| {
                        let section = &owner.sections[sec.index()];
                        let align = section.sh_addralign.max(1);
                        if selected.st_value == 0 {
                            align
                        } else {
                            align.min(1u64 << selected.st_value.trailing_zeros())
                        }
                    });
                    Some(Input {
                        size: selected.st_size,
                        alignment,
                        owner: owner.name,
                        rank: ranks.files.0[def.file.index()],
                    })
                } else if matches!(global.visibility(), 1 | 2) {
                    // A hidden or internal common never binds to a shared
                    // object's definition (GNU ld PR 14170).
                    None
                } else {
                    // A strong, sized .bss-style definition in a shared object
                    // is a dynamic common to GNU ld: it merges with the
                    // object's common without size or alignment warnings.
                    dsos.iter()
                        .zip(ranks.dsos.0)
                        .find_map(|(dso, &rank)| dso.definition(global.name()).map(|selected| (dso, rank, selected)))
                        .and_then(|(dso, rank, selected)| {
                            // A function, thread-local or weak definition does not
                            // meet the common at all: the common wins, unremarked.
                            let enlarges = dso.enlarges_common(selected);
                            let dynamic_common = selected.size > 0 && enlarges && !dso.displaces_common(selected);
                            (enlarges && !dynamic_common).then(|| Input {
                                size: selected.size,
                                // GNU ld checks the address in a linked DSO.
                                // A copy relocation needs its own, weaker guarantee.
                                alignment: if selected.value == 0 {
                                    dso.copy_alignment(selected)
                                } else {
                                    1u64 << selected.value.trailing_zeros()
                                },
                                owner: &dso.name,
                                rank,
                            })
                        })
                };
                let Some(normal) = definition else { continue };
                let common = Input {
                    size: symbol.st_size,
                    alignment: symbol.st_value,
                    owner: object.name,
                    rank: ranks.files.0[file_index],
                };
                if common.rank < normal.rank {
                    let (prior, _) = overridden.entry(id).or_insert((common, normal));
                    let alignment = prior.alignment.max(common.alignment);
                    if common.size > prior.size || (common.size == prior.size && common.rank < prior.rank) {
                        *prior = common;
                    }
                    prior.alignment = alignment;
                } else if common.alignment > normal.alignment {
                    // A later common can require stricter alignment, but
                    // cannot change the size of an existing definition.
                    common.warn_alignment(&mut messages, &diagnostics.symbol(global.name()), normal);
                }
            }
        }
        for (id, (common, normal)) in overridden {
            let name = diagnostics.symbol(resolution.globals[id.index()].name());
            if common.alignment > normal.alignment {
                common.warn_alignment(&mut messages, &name, normal);
            }
            // A zero st_size in either input leaves the size unspecified.
            if common.size != 0 && normal.size != 0 && common.size != normal.size {
                messages.push((
                    format!(
                        "size of symbol `{name}' changed from {} in {} to {} in {}",
                        common.size, common.owner, normal.size, normal.owner
                    ),
                    CommonWarning::Size,
                ));
            }
        }
    }
    messages.sort_unstable();
    messages.dedup();
    for (message, warning) in messages {
        use bald_args_diagnostics::WarningDependency;
        // Overrides and discrepancies can depend on the definition's size
        // and alignment. Only the duplicate depends on resolution alone.
        let (dependency, note) = match warning {
            CommonWarning::Duplicate => (WarningDependency::CommonResolution, None),
            CommonWarning::Override => (WarningDependency::Unknown, None),
            CommonWarning::Alignment => (WarningDependency::Unknown, Some("alignment")),
            CommonWarning::Size => (WarningDependency::Unknown, Some("size")),
        };
        diagnostics.warn_with_dependency(format_args!("{message}"), dependency);
        // GNU ld 2.44 follows each size or alignment warning with a note.
        if let Some(kind) = note {
            diagnostics
                .warn(format_args!("NOTE: {kind} discrepancies can cause real problems.  Investigation is advised."));
        }
    }
}

#[derive(Clone, Copy)]
struct Input<'a> {
    size: u64,
    alignment: u64,
    owner: &'a str,
    rank: usize,
}

impl Input<'_> {
    fn warn_alignment(self, messages: &mut Vec<(String, CommonWarning)>, name: &str, normal: Self) {
        messages.push((
            format!(
                "alignment {} of normal symbol `{name}' in {} is smaller than {} used by the common definition in {}",
                normal.alignment, normal.owner, self.alignment, self.owner
            ),
            CommonWarning::Alignment,
        ));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum CommonWarning {
    Duplicate,
    Override,
    Alignment,
    Size,
}
