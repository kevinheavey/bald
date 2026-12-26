//! Keep the flat name and reference tables for a pure placement change.
use bald_macho_incr_changed::Changed;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_slots_state::seal::Fields;
use bald_macho_incr_state::{AtomState, GlobalState, ObjectState, StateView};

/// The caller has ruled out new slots, renames and library policy changes.
/// Check whether only the locations recorded for atoms and definitions
/// changed. Otherwise the caller rebuilds the state in full.
pub fn placements(
    par: &bald_par::Par,
    state: &StateView<'_>,
    mini: &Mini,
    changed: &[Changed],
    uuid: [u8; 16],
    strings_used: u64,
) -> Option<Vec<u8>> {
    let rows = rows(state, mini, changed)?;
    state.encode_placements(par, uuid, strings_used, &mini.cursors, &rows.globals, &rows.objects)
}

/// Just the field writes for [`placements`].
pub fn fields(
    par: &bald_par::Par,
    state: &StateView<'_>,
    mini: &Mini,
    changed: &[Changed],
    uuid: [u8; 16],
    strings_used: u64,
) -> Option<Fields> {
    let rows = rows(state, mini, changed)?;
    state.placement_fields(par, uuid, strings_used, &mini.cursors, &rows.globals, &rows.objects)
}

struct Rows {
    globals: Vec<(usize, GlobalState)>,
    objects: Vec<(usize, Vec<AtomState>)>,
}

fn rows(state: &StateView<'_>, mini: &Mini, changed: &[Changed]) -> Option<Rows> {
    if !mini.removed.is_empty()
        || mini.objects.len() != changed.len()
        || mini.out_secs.len() != state.section_count()
        || mini.cursors.len() != state.section_count()
        || changed.iter().any(|object| object.index >= state.object_count())
    {
        return None;
    }
    // An interior reference rules out a future entry thunk. A retained
    // restriction already covers the same address dependency.
    for name in &mini.interior {
        if let Some(index) = state.global_index_bytes(mini.names.get(name)) {
            (unique(state, index) && state.global_at(index).flags & GlobalState::INTERIOR != 0).then_some(())?;
        }
    }
    for index in 0..state.section_count() {
        let mut old = state.section(index);
        old.cursor = mini.cursors[index];
        (old == super::section_state(mini, index)).then_some(())?;
    }

    // A reference can populate both the import and global tables. Each
    // object's runs and flags must still agree, including dead declarations.
    // Unchanged objects keep their original import order. Reconstructing
    // refs from both tables would put names shared with globals first.
    let mut seen = rustc_hash::FxHashSet::default();
    let mut objects = Vec::with_capacity(changed.len());
    for (i, (object, atoms)) in changed.iter().zip(super::placed_atoms(mini)).enumerate() {
        seen.insert(object.index).then_some(())?;
        let new = super::placed_object(state, mini, i, object, atoms);
        unchanged(state, object.index, &new).then_some(())?;
        objects.push((object.index, new.atoms));
    }
    // Even without new slots a patch may gain an import or change its
    // provider, how long it must be held, or a selector's live use count.
    let imports = super::imports_after(state, mini, &[]);
    state
        .imports()
        .map(|old| (old.name, old.kind, old.got, old.tlv))
        .eq(imports.iter().map(|new| (new.name.as_str(), new.kind, new.got, new.tlv)))
        .then_some(())?;
    state.local_got().all(|(name, _)| state.global(name).is_some()).then_some(())?;

    // Check both directions: the same indices must be defined exactly
    // once, and encode_placements also checks each definition's owner.
    let mut defs = Vec::new();
    super::append_definitions(state, mini, changed, &mut defs);
    let mut globals = Vec::with_capacity(defs.len());
    for def in defs {
        let index = state.global_index(&def.name)?;
        unique(state, index).then_some(())?;
        globals.push((index, def));
    }
    globals.sort_unstable_by_key(|&(index, _)| index);
    let mut old: Vec<_> = changed.iter().flat_map(|object| state.defines(object.index)).collect();
    old.sort_unstable();
    old.windows(2).all(|pair| pair[0] != pair[1]).then_some(())?;
    old.into_iter().eq(globals.iter().map(|&(index, _)| index)).then_some(())?;
    Some(Rows { globals, objects })
}

// Lossy spellings can collide. An indexed update must identify one row.
fn unique(state: &StateView<'_>, index: usize) -> bool {
    let name = state.global_at(index).name;
    (index == 0 || state.global_at(index - 1).name != name)
        && (index + 1 == state.global_count() || state.global_at(index + 1).name != name)
}

fn unchanged(state: &StateView<'_>, index: usize, new: &ObjectState) -> bool {
    if state.object_name(index) != new.name
        || state.object_commons(index) != new.commons
        || state.atoms(index).count() != new.atoms.len()
        || state.encoded_selector_refs(index).encoded() != new.selector_refs.encoded()
        || !new.tentative.is_empty()
        || state.tentative(index).next().is_some()
    {
        return false;
    }
    let live = |name| new.dead_refs.binary_search(name).is_err();
    let globals = new.refs.iter().filter_map(|name| state.global_index(name).map(|id| (id, live(name))));
    let imports = new.refs.iter().filter_map(|name| {
        let id = state.import_index(name)?;
        state.import_at(id).objc().is_none().then(|| (id, new.weak_refs.binary_search(name).is_ok(), live(name)))
    });
    let copies = new.weak_copies.iter().filter_map(|(name, hidden)| state.global_index(name).map(|id| (id, *hidden)));
    state.refs(index).eq(globals.clone().map(|(id, _)| id))
        && state.live_refs(index).eq(globals.filter_map(|(id, live)| live.then_some(id)))
        && state.import_declarations(index).eq(imports)
        && state.weak_copies(index).eq(copies)
}
