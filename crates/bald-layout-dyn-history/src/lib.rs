//! Regular-object events from the positional resolution history: where
//! earlier inputs defined or demanded the names shared libraries also hold.
use bald_dso_selection_policy::common_positions;
use bald_dso_selection_policy::order::InputOrder;
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_input_types::{FileId, FileRef, GlobalId};
use bald_layout_dyn_common::NameFilter;
use bald_layout_dyn_demand::{RegularEvent, RegularSchedule};
use bald_par::ParIteratorExt;
use bald_resolve_types::{Definition, PositionalHistory, Resolution};
use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// Schedule the regular definitions and demands that the positional
/// resolution history records, at the input positions where they happened.
pub fn collect_history_events<'link>(
    par: &bald_par::Par,
    files: &[FileRef<'link>],
    dsos: &[SharedObject<'link>],
    resolution: &Resolution<'link>,
    order: InputOrder<'_>,
    schedule: &mut RegularSchedule<'link>,
) {
    let mut historical_globals = FxHashSet::default();
    let mut prior_common_globals = FxHashSet::default();
    let mut after_reference = Vec::new();
    for &history in &resolution.positional_history {
        match history {
            PositionalHistory::Demand { global, file } => {
                after_reference.push((global, file));
            }
            PositionalHistory::WeakDefinition { global, .. } => {
                historical_globals.insert(global);
            }
            PositionalHistory::CommonDefinition { global, .. } => {
                historical_globals.insert(global);
                prior_common_globals.insert(global);
            }
        }
    }
    let mut relevant_globals = FxHashSet::default();
    let mut common_globals = FxHashSet::default();
    if resolution.has_common || !historical_globals.is_empty() {
        let mut filter = NameFilter::new(historical_globals.len() + prior_common_globals.len());
        for &index in &historical_globals {
            filter.insert(resolution.globals[index.index()].name());
        }
        if resolution.has_common {
            for global in &resolution.globals {
                if matches!(global.def, Definition::Common { .. }) {
                    filter.insert(global.name());
                }
            }
        }
        let consider = |name: &[u8]| {
            if !filter.may_contain(name) {
                return None;
            }
            let global_index = resolution.lookup_idx(name)?;
            let final_common = matches!(resolution.globals[global_index.index()].def, Definition::Common { .. });
            let relevant = final_common || historical_globals.contains(&global_index);
            let common = final_common || prior_common_globals.contains(&global_index);
            (relevant || common).then_some((global_index, relevant, common))
        };
        let found: Vec<(GlobalId, bool, bool)> = par
            .iter(dsos)
            .map_par(|par, dso| {
                let refs = par
                    .iter(&dso.refs)
                    .filter(|reference| reference.kind == DsoRefKind::Strong)
                    .filter_map(|reference| consider(reference.name));
                let defs = dso.defs.par_iter(par).filter_map(|(name, _)| consider(name));
                refs.chain(defs)
            })
            .flatten()
            .collect();
        for (global_index, relevant, common) in found {
            if relevant {
                relevant_globals.insert(global_index);
            }
            if common {
                common_globals.insert(global_index);
            }
        }
    }
    mark_referenced_dso_definitions(par, dsos, resolution, &after_reference, &mut relevant_globals);
    for (at, global) in
        bald_dso_selection_policy::local_positions(par, files, resolution, order.file_positions, &relevant_globals)
    {
        schedule.events.push((at, RegularEvent::Definition(resolution.globals[global.index()].name())));
    }
    for &(global_index, file) in &after_reference {
        if !relevant_globals.contains(&global_index) {
            continue;
        }
        historical_globals.insert(global_index);
        schedule.events.push((
            order.file_positions.get(file.index()).copied().unwrap_or(0),
            RegularEvent::Demand(resolution.globals[global_index.index()].name(), false),
        ));
    }
    for &history in &resolution.positional_history {
        if let PositionalHistory::WeakDefinition { global, file } = history
            && relevant_globals.contains(&global)
        {
            schedule.events.push((
                order.file_positions.get(file.index()).copied().unwrap_or(0),
                RegularEvent::WeakDefinition(resolution.globals[global.index()].name()),
            ));
        }
    }
    schedule.events.extend(common_positions(files, resolution, order.file_positions, &common_globals).into_iter().map(
        |(at, global, local)| {
            (
                at,
                if local {
                    RegularEvent::Definition(resolution.globals[global.index()].name())
                } else {
                    RegularEvent::CommonDefinition(resolution.globals[global.index()].name())
                },
            )
        },
    ));
    for global_index in historical_globals {
        if !relevant_globals.contains(&global_index) {
            continue;
        }
        let global = &resolution.globals[global_index.index()];
        if let Definition::Section(definition) = global.def {
            if resolution.defsym_aliases.binary_search(&global_index).is_ok()
                && matches!(resolution.original_script_defs.get(&global_index), Some(Definition::Common { .. }))
            {
                continue;
            }
            schedule.scheduled_definitions.insert(global_index);
            schedule.events.push((
                order.file_positions.get(definition.file.index()).copied().unwrap_or(0),
                RegularEvent::Definition(global.name()),
            ));
        }
    }
}
#[expect(clippy::wildcard_enum_match_arm)]
fn mark_referenced_dso_definitions(
    par: &bald_par::Par,
    dsos: &[SharedObject],
    resolution: &Resolution,
    after_reference: &[(GlobalId, FileId)],
    relevant: &mut FxHashSet<GlobalId>,
) {
    let mut unproven = Vec::new();
    for &(global_index, file) in after_reference {
        match resolution.globals[global_index.index()].def {
            Definition::Dynamic { source, .. } if source.dso().is_some() => {
                relevant.insert(global_index);
            }
            _ => unproven.push((global_index, file)),
        }
    }
    let after_reference = unproven.as_slice();
    let definition_count: usize = dsos.iter().map(|dso| dso.defs.len()).sum();
    if after_reference.len().saturating_mul(dsos.len()) <= definition_count {
        let defined: Vec<GlobalId> = par
            .iter(after_reference)
            .filter_map(|&(global_index, _)| {
                let name = resolution.globals[global_index.index()].name();
                dsos.iter().any(|dso| dso.defs.contains_key(name)).then_some(global_index)
            })
            .collect();
        relevant.extend(defined);
    } else if !after_reference.is_empty() {
        let mut referenced = vec![false; resolution.globals.len()];
        let mut filter = NameFilter::new(after_reference.len());
        for &(global_index, _) in after_reference {
            referenced[global_index.index()] = true;
            filter.insert(resolution.globals[global_index.index()].name());
        }
        let defined: Vec<GlobalId> = par
            .iter(dsos)
            .map_par(|par, dso| {
                dso.defs.par_iter(par).filter_map(|(&name, _)| {
                    if !filter.may_contain(name) {
                        return None;
                    }
                    let global_index = resolution.lookup_idx(name)?;
                    referenced[global_index.index()].then_some(global_index)
                })
            })
            .flatten()
            .collect();
        relevant.extend(defined);
    }
}
