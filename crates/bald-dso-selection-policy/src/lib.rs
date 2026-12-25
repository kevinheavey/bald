pub mod forced;
pub mod order;
pub mod required;
use bald_dynamic::{DsoRefKind, SharedObject};
use bald_elf_types::STT_NOTYPE;
use bald_input_types::{DsoId, FileRef, GlobalId};
use bald_resolve_types::{Definition, DynamicSource, Global, Resolution};
use rayon::iter::{IndexedParallelIterator, ParallelIterator};
use rustc_hash::FxHashSet;

/// A command-line root can retain an archive DSO before a later regular
/// definition replaces it; an earlier definition already settled the root.
fn forced_archive_root(global: &Global<'_>, order: order::InputOrder<'_>, dso: DsoId) -> bool {
    if !matches!(global.strong_reference(), Some(bald_resolve_types::StrongReference::Forced)) {
        return false;
    }
    match global.def {
        Definition::Dynamic { .. } => true,
        Definition::Section(origin) => {
            let definition = order.file_position(origin.file).unwrap_or(origin.file.index());
            let library = order.dso_position(dso).unwrap_or(dso.index());
            definition > library
        }
        Definition::WeakUndef
        | Definition::DeferredUndef
        | Definition::Common { .. }
        | Definition::LinkerDefined
        | Definition::Absolute { .. }
        | Definition::DiscardedCommon { .. } => false,
    }
}

pub fn selected_metadata(
    dsos: &[SharedObject<'_>],
    global: &Global<'_>,
    retained: &[DsoId],
    lld: bool,
) -> (DynamicSource, u8, u64) {
    if let Definition::Dynamic { source, sym_type, size, .. } = global.def {
        if !lld && source.dso().is_some_and(|id| retained.contains(&id)) {
            return (source, sym_type, size);
        }
        // LLD binds a weak reference once. Dropping that provider demotes the
        // reference; it must not search the remaining scope for a replacement.
        if lld && global.strong_reference().is_none() && source.dso().is_some_and(|id| !retained.contains(&id)) {
            return (DynamicSource::UNRESOLVED, global.unresolved_type(), 0);
        }
    }
    let retained_dsos = retained.iter().map(|&index| (index, &dsos[index.index()]));
    if let Some((dso, symbol)) = bald_dynamic::first_definition(retained_dsos, global.name()) {
        return (DynamicSource::provider(dso), symbol.import_type(), symbol.size);
    }
    let sym_type = retained
        .iter()
        .filter(|_| !lld)
        .find_map(|&index| {
            dsos[index.index()].refs.iter().find_map(|reference| {
                (reference.kind != DsoRefKind::Needed && reference.name == global.name())
                    .then_some(reference.sym_type)
                    .filter(|ty| *ty != STT_NOTYPE)
            })
        })
        .unwrap_or_else(|| global.unresolved_type());
    (DynamicSource::UNRESOLVED, sym_type, 0)
}

/// The same where the first `skipped` libraries don't mention the name, except the one that the
/// import is bound to. `reordered` says that the libraries are in another order than the one in
/// which names were bound.
#[inline]
pub fn settled_metadata(
    dsos: &[SharedObject<'_>],
    global: &Global<'_>,
    (retained, reordered): (&[DsoId], bool),
    skipped: usize,
    lld: bool,
) -> (DynamicSource, u8, u64) {
    let mut searched = retained;
    if skipped != 0 {
        let (front, rest) = retained.split_at(skipped);
        // Usually the import is bound to the first library that the search would ask.
        let behind = |id: DsoId| rest.first().is_none_or(|&first| first != id) && front.contains(&id);
        if !matches!(global.def, Definition::Dynamic { source, .. } if source.dso().is_some_and(behind)) {
            searched = rest;
        }
    }
    if reordered && matches!(global.def, Definition::Dynamic { .. }) {
        let loaded = searched.iter().map(|&id| (id, &dsos[id.index()]));
        if let Some((dso, symbol)) = bald_dynamic::first_definition(loaded, global.name()) {
            return (DynamicSource::provider(dso), symbol.import_type(), symbol.size);
        }
    }
    selected_metadata(dsos, global, searched, lld)
}

/// Validate LLD patterns even when GC removes every matching import.
/// Actual provider retention follows the regular forced-name demands.
pub fn validate_undefined_globs(globs: &[String]) -> anyhow::Result<()> {
    for glob in globs {
        bald_symbol_pattern::Pattern::parse_lld(glob).map_err(anyhow::Error::msg)?;
    }
    Ok(())
}

/// Retain each COMMON arrival: a later declaration can replace a regular weak
/// definition after an earlier declaration was displaced by a DSO provider.
pub fn common_positions(
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    positions: &[usize],
    relevant: &FxHashSet<GlobalId>,
) -> Vec<(usize, GlobalId, bool)> {
    let mut events = Vec::new();
    if !relevant.is_empty() {
        for (file, globals) in resolution.file_globals.iter().enumerate() {
            for (local, &global) in globals.iter().enumerate() {
                if relevant.contains(&global) && files[file].symbols[files[file].first_global + local].is_common() {
                    events.push((
                        positions.get(file).copied().unwrap_or(0),
                        global,
                        files[file].symbols[files[file].first_global + local].st_other & 3 != 0,
                    ));
                }
            }
        }
    }
    events
}

/// Forced roots alone do not make an as-needed DSO useful. A regular
/// reference remains a use even when a forced root owns its provenance.
#[inline]
pub fn regular_demand(
    global: &Global<'_>,
    files: &[FileRef<'_>],
    resolution: &bald_resolve_types::Resolution<'_>,
) -> bool {
    global.strong_reference() != Some(bald_resolve_types::StrongReference::Forced)
        || files.iter().enumerate().any(|(fi, o)| {
            o.symbols[o.first_global..].iter().enumerate().any(|(si, s)| {
                s.is_undef()
                    && s.binding() != bald_elf_types::STB_WEAK
                    && resolution.globals[resolution.file_globals[fi][si].index()].name() == global.name()
            })
        })
}

/// Visibility is merged when an input arrives, not retroactively at a DSO.
/// The usual all-default case needs no additional object-symbol scan.
pub fn local_positions(
    par: &bald_par::Par,
    files: &[FileRef<'_>],
    resolution: &Resolution<'_>,
    positions: &[usize],
    relevant: &FxHashSet<GlobalId>,
) -> Vec<(usize, GlobalId)> {
    let local: FxHashSet<_> =
        relevant.iter().copied().filter(|id| resolution.globals[id.index()].visibility() != 0).collect();
    if local.is_empty() {
        return Vec::new();
    }
    // Every file's globals: test visibility before the set, and in parallel
    // (an indexed collect keeps file order).
    par.iter(&resolution.file_globals)
        .enumerate()
        .flat_map_iter(|(file, globals)| {
            let object = files[file];
            let (local, at) = (&local, positions.get(file).copied().unwrap_or(0));
            globals.iter().enumerate().filter_map(move |(index, &global)| {
                (object.symbols[object.first_global + index].st_other & 3 != 0 && local.contains(&global))
                    .then_some((at, global))
            })
        })
        .collect()
}

pub fn collect_nonpositional_common<'link>(
    par: &bald_par::Par,
    dsos: &[SharedObject<'link>],
    resolution: &Resolution<'link>,
    state: &mut bald_layout_dyn_demand::DemandState<'link>,
) {
    for history in &resolution.positional_history {
        if let bald_resolve_types::PositionalHistory::CommonDefinition { global, .. } = *history {
            let global = &resolution.globals[global.index()];
            if let Definition::Dynamic { source, .. } = global.def
                && let Some(provider) = source.dso()
            {
                state.common_providers.insert(global.name(), provider);
            }
        }
    }
    for dso in dsos {
        for (name, symbol) in dso.defs.iter(par) {
            if !dso.common_checked
                && dso.displaces_common(symbol)
                && resolution
                    .lookup(name)
                    .is_some_and(|global| global.visibility() == 0 && matches!(global.def, Definition::Common { .. }))
            {
                state.unresolved.entry(name).or_default().common = true;
                state.available_regular_defs.insert(name);
            }
        }
    }
}

/// Undefined TLS definitions must never satisfy a loader hash lookup.
pub fn unhashed_tls(resolution: &Resolution<'_>, id: bald_input_types::GlobalId) -> bool {
    let global = &resolution.globals[id.index()];
    global.is_undefined_weak(resolution.values.get(id)) && global.tls & bald_resolve_types::TLS_REFERENCE != 0
}

/// Check the representable dynamic-symbol count before allocating the tables.
pub fn symbol_count(counts: &[usize]) -> anyhow::Result<()> {
    let count = counts
        .iter()
        .try_fold(1usize, |sum, count| sum.checked_add(*count))
        .ok_or_else(|| anyhow::anyhow!("dynamic-symbol count overflows usize"))?;
    u32::try_from(count).map_err(|_| anyhow::anyhow!("dynamic-symbol count exceeds u32"))?;
    Ok(())
}
