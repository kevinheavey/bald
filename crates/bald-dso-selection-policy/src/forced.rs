use bald_input_types::FileRef;
use bald_resolve_types::{Resolution, StrongReference};
pub fn files<'a>(files: &[FileRef<'a>], resolution: &Resolution<'a>) -> rustc_hash::FxHashMap<&'a [u8], usize> {
    let mut map = rustc_hash::FxHashMap::default();
    for (index, o) in files.iter().enumerate() {
        for (si, s) in o.symbols[o.first_global..].iter().enumerate() {
            if s.is_undef() && s.binding() != bald_elf_types::STB_WEAK {
                let name = resolution.globals[resolution.file_globals[index][si].index()].name();
                if resolution.lookup(name).is_some_and(|g| g.strong_reference() == Some(StrongReference::Forced)) {
                    map.entry(name).or_insert(index);
                }
            }
        }
    }
    map
}

/// Script assignments settle after positional DSO selection in GNU mode.
fn script_demands<'a, 'link>(
    resolution: &'a Resolution<'link>,
    positions: &'a [usize],
    objects: &'a [FileRef<'link>],
) -> impl Iterator<Item = (usize, &'link [u8])> + 'a {
    let forced = resolution
        .original_script_defs
        .keys()
        .any(|id| resolution.globals[id.index()].strong_reference() == Some(StrongReference::Forced))
        .then(|| files(objects, resolution));
    resolution.original_script_defs.keys().filter_map(move |id| {
        let global = &resolution.globals[id.index()];
        let file = match global.strong_reference() {
            Some(StrongReference::File(file)) => file.index(),
            Some(StrongReference::Forced) => *forced.as_ref()?.get(global.name())?,
            _ => return None,
        };
        Some((positions.get(file).copied().unwrap_or(0), global.name()))
    })
}

pub fn archive_demands<'link>(
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    order: crate::order::InputOrder<'_>,
    state: &mut bald_layout_dyn_demand::DemandState<'link>,
) {
    for (index, dso) in dsos.iter().enumerate().filter(|(_, dso)| dso.archive_mode.is_some()) {
        let library = bald_input_types::DsoId::from_usize_unchecked(index);
        for &name in dso.defs.keys() {
            if resolution.lookup(name).is_some_and(|global| crate::forced_archive_root(global, order, library)) {
                state.unresolved.entry(name).or_default().archive = true;
            }
        }
    }
}

/// Original object definitions participate before late script assignments.
fn script_definitions<'a, 'link>(
    resolution: &'a Resolution<'link>,
    positions: &'a [usize],
) -> impl Iterator<Item = (usize, &'link [u8])> + 'a {
    resolution.original_script_defs.iter().filter_map(|(&id, definition)| {
        let bald_resolve_types::Definition::Section(definition) = definition else {
            return None;
        };
        Some((positions.get(definition.file.index()).copied().unwrap_or(0), resolution.globals[id.index()].name()))
    })
}

/// GNU wrapping can redirect an undefined reference onto a DSO's own export.
pub fn self_demand(dso: &bald_dynamic::SharedObject<'_>, mut defined_before: impl FnMut(&[u8]) -> bool) -> bool {
    dso.refs.iter().any(|reference| {
        reference.kind == bald_dynamic::DsoRefKind::Strong
            && dso.definition(reference.name).is_some()
            && !defined_before(reference.name)
    })
}

pub fn script_events<'a, 'link>(
    resolution: &'a Resolution<'link>,
    positions: &'a [usize],
    objects: &'a [FileRef<'link>],
) -> impl Iterator<Item = (usize, bald_layout_dyn_demand::RegularEvent<'link>)> + 'a {
    use bald_layout_dyn_demand::RegularEvent;
    script_definitions(resolution, positions)
        .map(|(at, name)| (at, RegularEvent::Definition(name)))
        .chain(script_demands(resolution, positions, objects).map(|(at, name)| (at, RegularEvent::Demand(name, false))))
        .chain(script_commons(resolution, positions, objects))
}

fn script_commons<'link>(
    resolution: &Resolution<'link>,
    positions: &[usize],
    objects: &[FileRef<'link>],
) -> Vec<(usize, bald_layout_dyn_demand::RegularEvent<'link>)> {
    let common: rustc_hash::FxHashSet<_> = resolution
        .original_script_defs
        .iter()
        .filter_map(|(&id, definition)| {
            matches!(definition, bald_resolve_types::Definition::Common { .. }).then_some(id)
        })
        .collect();
    let mut events = Vec::new();
    if !common.is_empty() {
        for (file, globals) in resolution.file_globals.iter().enumerate() {
            for (local, &id) in globals.iter().enumerate() {
                if common.contains(&id) && objects[file].symbols[objects[file].first_global + local].is_common() {
                    events.push((
                        positions.get(file).copied().unwrap_or(0),
                        bald_layout_dyn_demand::RegularEvent::CommonDefinition(resolution.globals[id.index()].name()),
                    ));
                }
            }
        }
    }
    events
}

/// `-u SYM` (with EXTERN and `--require-defined`, which GNU ld lists with
/// it) is a reference the user asked for, so the `--as-needed` library
/// that supplies SYM is needed, as for an object's reference (GNU ld PR
/// 32816; ld.lld and GNU ld 2.44 drop the library). GNU ld meets it from
/// the start of the line, so an object read before the library may answer
/// it; ld.lld binds it to the first library defining it unless an object
/// does.
pub fn requested_demands<'link>(
    names: &[bald_script_name::Name],
    dsos: &[bald_dynamic::SharedObject<'link>],
    resolution: &Resolution<'link>,
    order: crate::order::InputOrder<'_>,
    (state, schedule): (
        &mut bald_layout_dyn_demand::DemandState<'link>,
        &mut bald_layout_dyn_demand::RegularSchedule<'link>,
    ),
) {
    for name in names.iter().map(bald_script_name::Name::as_bytes) {
        // Under `--wrap=SYM` a defined `__wrap_SYM` answers the request.
        let mut wrapper = b"__wrap_".to_vec();
        wrapper.extend_from_slice(name);
        if resolution.lookup(&wrapper).is_some_and(|wrapper| wrapper.rank != bald_resolve_types::RANK_UNDEF) {
            continue;
        }
        if order.positional {
            if let Some(id) = resolution.lookup_idx(name) {
                let global = &resolution.globals[id.index()];
                if let bald_resolve_types::Definition::Section(definition) = global.def
                    && schedule.scheduled_definitions.insert(id)
                {
                    let position = order.file_position(definition.file).unwrap_or(0);
                    schedule.definitions.push(std::cmp::Reverse((position, id)));
                }
                schedule.events.push((0, bald_layout_dyn_demand::RegularEvent::Demand(global.name(), false)));
            }
        } else if resolution.lookup(name).is_none_or(|global| {
            matches!(global.def, bald_resolve_types::Definition::Dynamic { source, .. } if source.dso().is_some())
        }) && let Some((&name, _)) = dsos.iter().find_map(|dso| dso.defs.get_key_value(name))
        {
            state.unresolved.entry(name).or_default().regular = true;
        }
    }
}
