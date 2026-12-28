//! A sufficient reason to keep the library supplying every weak reference.
use bald_dynamic::SharedObject;
use bald_input_types::GlobalId;
use bald_layout_dyn_select::SelectionOptions;
use bald_resolve_types::{Definition, IR_COMMON_PROVIDER, PositionalHistory, Resolution, StrongReference};

/// The pre-scan GNU pass only demotes weak definitions whose provider is
/// dropped. A regular demand that reaches its provider keeps it permanently.
/// The full post-scan selection still decides order, metadata and diagnostics.
pub(super) fn kept(
    dsos: &[SharedObject<'_>],
    resolution: &Resolution<'_>,
    candidates: &[GlobalId],
    options: SelectionOptions<'_>,
) -> bool {
    let order = options.order;
    if options.lld
        || !order.positional
        || resolution.has_common
        || !resolution.original_script_defs.is_empty()
        || !resolution.defsym_aliases.is_empty()
        || !options.undefined_glob.is_empty()
        || !options.script_facts.unwrap_or_default().is_empty()
        || dsos.iter().any(|dso| dso.archive_mode.is_some())
    {
        return false;
    }

    let source = |id: &GlobalId| {
        let Definition::Dynamic { source, weak: true, .. } = resolution.globals[id.index()].def else {
            return None;
        };
        source.dso()
    };
    let Some(provider) = candidates.first().and_then(source) else {
        return false;
    };
    let Some(at) = order.dso_position(provider) else {
        return false;
    };
    let index = provider.index();
    let target = &dsos[index];
    // The loader retains the first used occurrence of a SONAME. A group
    // can visit its members in rank order before its first rescan.
    if candidates.iter().any(|id| source(id) != Some(provider))
        || dsos[..index].iter().any(|dso| dso.soname == target.soname)
        || target.rank != 0
            && dsos[index + 1..]
                .iter()
                .take_while(|dso| dso.rank == target.rank)
                .enumerate()
                .any(|(i, _)| order.ranks.dsos.0.get(index + 1 + i).is_none_or(|&before| before < at))
    {
        return false;
    }

    // collect_initial_demands schedules this file even when GC removes
    // its relocations. Require a plain name and an earlier position.
    let strong = &resolution.strong_dynamic_references;
    let Some(name) = strong.iter().find_map(|&id| {
        let global = &resolution.globals[id.index()];
        let Definition::Dynamic { source, weak: false, .. } = global.def else {
            return None;
        };
        let StrongReference::File(file) = global.strong_reference()? else {
            return None;
        };
        (source.dso() == Some(provider)
            && order.file_position(file)? < at
            && !global.name().contains(&b'@')
            && resolution.lookup_idx(global.name()) == Some(id))
        .then_some(global.name())
    }) else {
        return false;
    };

    // Replay can introduce an intervening definition, or restrict which
    // library may answer a displaced IR common.
    if resolution.positional_history.iter().any(|&item| {
        let (PositionalHistory::Demand { global, .. }
        | PositionalHistory::WeakDefinition { global, .. }
        | PositionalHistory::CommonDefinition { global, .. }) = item;
        resolution.globals[global.index()].name() == name
    }) || strong.iter().chain(candidates).any(|id| {
        let global = &resolution.globals[id.index()];
        global.undef_type & IR_COMMON_PROVIDER != 0 && global.name() == name
    }) {
        return false;
    }

    // A provider can be asked by hash or visited by key. Both paths must
    // agree, including for stale GNU tables. Bound the work on a long prefix.
    let mut budget = 128 * 1024;
    for (i, dso) in dsos[..=index].iter().enumerate() {
        let Some(keys) = dso.defs.key_slice() else {
            return false;
        };
        if keys.len() > budget || dso.defs.contains_key(name) != (i == index) || keys.contains(&name) != (i == index) {
            return false;
        }
        budget -= keys.len();
    }
    // A later walk can switch a non-exact library from a stale hash
    // table to an eager map. Preserve those walks. Libraries without
    // a covering hash table always use the map, including indirect ones.
    dsos[index + 1..].iter().all(|dso| dso.defs.in_symbol_order() || dso.hashed_definition(name).is_none())
}
