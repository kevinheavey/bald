pub mod refresh;

use bald_id::NonMaxU32;
use bald_macho_incr_place::place::Mini;
use bald_macho_incr_slots::{LocalSlot, LocalSource, NewSlots};
use bald_macho_incr_slots_state::weak_rank;
use bald_macho_incr_state::{AtomState, GlobalState, IncrState, ObjectState, SectionState, StateView};
use bald_macho_name_map::NameMap;
use bald_macho_patch_snapshot::{MemberKind, ObjectRecord, Snapshot};

/// The state after the patch: the changed objects' atoms and names, their
/// definitions, and the sections' new cursors.
pub fn next_state(
    state: &StateView<'_>,
    mini: &Mini,
    changed: &[bald_macho_incr_changed::Changed],
    renamed: &[(String, String)],
    slots: &[bald_macho_incr_slots::NewSlots],
    uuid: [u8; 16],
    strings_used: u64,
) -> IncrState {
    let changed_index: rustc_hash::FxHashMap<usize, usize> =
        changed.iter().enumerate().map(|(mini, object)| (object.index, mini)).collect();
    let renames: rustc_hash::FxHashMap<&str, &str> =
        renamed.iter().map(|(old, new)| (old.as_str(), new.as_str())).collect();
    let mut placed = placed_atoms(mini);
    // The recorded objects, then those the patch adds; one that is gone
    // keeps its place, holding nothing and named nothing, which no input
    // that takes its name again can be mistaken for.
    let gone: rustc_hash::FxHashSet<usize> = mini.removed.iter().copied().collect();
    let added = (changed.iter()).filter(|object| object.index >= state.object_count()).count();
    let objects = (0..state.object_count() + added)
        .map(|index| match changed_index.get(&index) {
            Some(&mini_index) => {
                placed_object(state, mini, mini_index, &changed[mini_index], std::mem::take(&mut placed[mini_index]))
            }
            None if gone.contains(&index) => ObjectState {
                commons: 0,
                name: String::new(),
                atoms: Vec::new(),
                refs: Vec::new(),
                selector_refs: Default::default(),
                weak_refs: Vec::new(),
                dead_refs: Vec::new(),
                weak_copies: Vec::new(),
                tentative: Vec::new(),
            },
            None => {
                let name = state.object_name(index);
                let mut weak_refs = Vec::new();
                // Each name once, though it is both a recorded global and an
                // import: every entry is encoded as its global and its
                // import reference both, so a repeat doubled them at each
                // patch (ripgrep's dev edit loop grew the state from 6.7 to
                // 82 MB in 18 patches, with patch-load from 9 to 110 ms).
                let mut seen = rustc_hash::FxHashSet::default();
                let refs = (state.refs(index).map(|global| state.global_at(global).name))
                    .chain(state.import_ref_strengths(index).map(|(import, weak)| {
                        let name = state.import_at(import).name;
                        if weak {
                            weak_refs.push(name.to_owned());
                        }
                        name
                    }))
                    .filter(|&name| seen.insert(name))
                    .map(str::to_owned)
                    .collect();
                weak_refs.sort_unstable();
                let mut dead_refs: Vec<_> = (state.dead_refs(index).map(|global| state.global_at(global).name))
                    .chain(state.dead_import_refs(index).map(|import| state.import_at(import).name))
                    .map(str::to_owned)
                    .collect();
                dead_refs.sort_unstable();
                ObjectState {
                    commons: state.object_commons(index),
                    name: renames.get(name).map_or(name, |new| new).to_owned(),
                    atoms: state.atoms(index).collect(),
                    selector_refs: bald_macho_incr_slots_state::selector_refs::SelectorRefs::copy_from(
                        state.encoded_selector_refs(index),
                    ),
                    weak_refs,
                    dead_refs,
                    refs,
                    weak_copies: (state.weak_copies(index))
                        .map(|(global, hidden)| (state.global_at(global).name.to_owned(), hidden))
                        .collect(),
                    tentative: state.tentative(index).map(|global| state.global_at(global).name.to_owned()).collect(),
                }
            }
        })
        .collect();
    let old_definers: rustc_hash::FxHashSet<u32> = (changed.iter().map(|object| object.index))
        .chain(mini.removed.iter().copied())
        .map(|index| index as u32)
        .collect();
    // A name a changed object now defines, whatever defined it before: a
    // weak one's dropped copy elsewhere loses its record.
    let redefined: rustc_hash::FxHashSet<&[u8]> = (mini.globals.iter())
        .filter(|(_, def)| matches!(def, bald_macho_core::Def::Section { .. }))
        .map(|(&name, _)| mini.names.get(name))
        .collect();
    let mut globals: Vec<GlobalState> = (0..state.global_count())
        .map(|index| state.global_at(index))
        .filter(|global| {
            !global.definer.is_some_and(|d| old_definers.contains(&d.get()))
                && !redefined.contains(global.name.as_bytes())
        })
        .map(|global| GlobalState {
            name: global.name.to_owned(),
            addr: global.addr,
            definer: global.definer,
            flags: global.flags,
        })
        .collect();
    let ranks = weak_ranks(mini);
    append_definitions(state, mini, changed, &ranks, &mut globals);
    for global in &mut globals {
        if becomes_unlike(state, mini, &ranks, global) {
            global.flags |= weak_rank::UNLIKE;
        }
    }
    if !mini.interior.is_empty() {
        for global in &mut globals {
            if mini.names.find(global.name.as_bytes()).is_some_and(|name| mini.interior.contains(&name)) {
                global.flags |= GlobalState::INTERIOR;
            }
        }
    }
    // A slot keeps its name while the image defines it: one a patch stops
    // defining holds an address the next patch must not trust, so a later
    // definition takes a new slot.
    let defined: rustc_hash::FxHashSet<&str> = globals.iter().map(|global| global.name.as_str()).collect();
    let local_got = (state.local_got())
        .filter(|(name, _)| defined.contains(name))
        .map(|(name, slot)| (name.to_owned(), slot))
        .chain((slots.iter()).filter_map(|slot| match slot {
            NewSlots::Local(LocalSlot { source: LocalSource::Name(name), got, .. }) => {
                Some((String::from_utf8_lossy(name).into_owned(), got.at))
            }
            NewSlots::Local(_) | NewSlots::Import(_) | NewSlots::Objc { .. } => None,
        }))
        .collect();
    IncrState {
        optional_dylibs: state.optional_dylibs().collect(),
        left_out_dylibs: state.left_out_dylibs().map(str::to_owned).collect(),
        has_weak_exports: state.has_weak_exports,
        has_weak_dylib_exports: state.has_weak_dylib_exports,
        has_weak_rust_dylib_exports: state.has_weak_rust_dylib_exports,
        uuid,
        strings_used,
        object_bytes: state.object_bytes,
        sections: (0..state.section_count()).map(|index| section_state(mini, index)).collect(),
        globals,
        imports: imports_after(state, mini, slots),
        local_got,
        local_symbol_slots: local_slots(state, slots, &gone),
        objects,
    }
}

fn section_state(mini: &Mini, index: usize) -> SectionState {
    let out = &mini.out_secs[index];
    SectionState {
        cursor: mini.cursors[index],
        segname: out.segname.clone(),
        sectname: out.sectname.clone(),
        flags: out.flags,
        align_pow2: out.align_pow2,
        addr: out.addr,
        offset: u64::from(out.offset),
        size: out.extent.allocated(),
    }
}

fn placed_atoms(mini: &Mini) -> Vec<Vec<AtomState>> {
    let mut placed: Vec<Vec<AtomState>> = vec![Vec::new(); mini.objects.len()];
    for &(object, _, atom) in &mini.placed {
        placed[object].push(atom);
    }
    placed
}

fn placed_object(
    state: &StateView<'_>,
    mini: &Mini,
    mini_index: usize,
    object: &bald_macho_incr_changed::Changed,
    atoms: Vec<AtomState>,
) -> ObjectState {
    let (refs, weak_refs, dead_refs) = mini_refs(mini, mini_index);
    ObjectState {
        commons: bald_macho_incr_refs::commons::retained_shape(state, &mini.objects[mini_index]),
        name: object.name.clone(),
        atoms,
        refs,
        selector_refs: selectors(mini, mini_index),
        weak_refs,
        dead_refs,
        weak_copies: mini_weak_copies(mini, mini_index),
        tentative: bald_macho_incr_refs::commons::declared(&mini.objects[mini_index]),
    }
}

/// How good the best weak copy of each name is that the changed objects hold,
/// and whether they hold others.
fn weak_ranks(mini: &Mini) -> NameMap<(u8, bool)> {
    let mut ranks = NameMap::<(u8, bool)>::default();
    for (oi, object) in mini.objects.iter().enumerate() {
        for si in 0..object.symbols.len() {
            let Some(rank) = bald_macho_weak_rank::rank(object, si) else { continue };
            let name = mini.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(oi, si));
            let (best, unlike) = ranks.entry(name).or_insert((rank, false));
            *unlike |= *best != rank;
            *best = rank.min(*best);
        }
    }
    ranks
}

/// Whether the changed objects bring the first weak copy of `global` that is
/// unlike the others.
fn becomes_unlike(state: &StateView<'_>, mini: &Mini, ranks: &NameMap<(u8, bool)>, global: &GlobalState) -> bool {
    let copies = mini.names.find(global.name.as_bytes()).and_then(|name| ranks.get(&name));
    let Some(&(best, unlike)) = copies.filter(|_| global.flags & weak_rank::UNLIKE == 0) else { return false };
    let recorded = state.global_index(&global.name).filter(|&index| state.weak_copy_counts(index).0 > 1);
    unlike
        || weak_rank::get(global.flags) != Some(best)
        || recorded.is_some_and(|index| weak_rank::get(state.global_at(index).flags) != Some(best))
}

fn append_definitions(
    state: &StateView<'_>,
    mini: &Mini,
    changed: &[bald_macho_incr_changed::Changed],
    ranks: &NameMap<(u8, bool)>,
    globals: &mut Vec<GlobalState>,
) {
    // The absolute names the changed objects define, which the globals
    // above do not hold apart from the names they refer to.
    for (object_index, object) in mini.objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab() || !symbol.is_ext() || !symbol.is_absolute() {
                continue;
            }
            let name = mini
                .object_names
                .get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object_index, symbol_index));
            let spelled = String::from_utf8_lossy(mini.names.get(name)).into_owned();
            let flags = state.global(&spelled).map_or(GlobalState::SEEN_OUTSIDE, |global| global.flags);
            globals.push(GlobalState {
                name: spelled,
                addr: symbol.n_value,
                definer: NonMaxU32::new(changed[object_index].index as u32),
                flags: (flags & !(GlobalState::WEAK | GlobalState::THUNK | GlobalState::COMMON | GlobalState::PRIVATE))
                    | GlobalState::ABSOLUTE
                    | if symbol.is_private_ext() { GlobalState::PRIVATE } else { 0 },
            });
        }
    }
    let private: rustc_hash::FxHashSet<_> = (mini.objects.iter().enumerate())
        .flat_map(|(object, input)| {
            (input.symbols.iter().enumerate())
                .filter(|(_, symbol)| !symbol.is_stab() && symbol.is_ext() && symbol.is_private_ext())
                .map(move |(symbol, _)| {
                    (
                        object,
                        mini.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, symbol)),
                    )
                })
        })
        .collect();
    let thunks: rustc_hash::FxHashMap<_, u64> = mini.thunks.iter().map(|thunk| (thunk.name, thunk.at)).collect();
    for (&name, &def) in &mini.globals {
        let bald_macho_core::Def::Section { obj, .. } = def else {
            continue;
        };
        let spelled = String::from_utf8_lossy(mini.names.get(name)).into_owned();
        // What else supplies a name the state does not hold is not known.
        let mut flags =
            state.global(&spelled).map_or(GlobalState::SEEN_OUTSIDE | GlobalState::SUPPLIED, |global| global.flags);
        // Definition kinds are current facts, not persistent address proofs.
        flags &= !(GlobalState::WEAK | GlobalState::ABSOLUTE | GlobalState::COMMON | GlobalState::PRIVATE);
        flags = weak_rank::with(flags, ranks.get(&name).map_or(bald_macho_weak_rank::NONE, |&(best, _)| best));
        if private.contains(&(obj.index(), name)) {
            flags |= GlobalState::PRIVATE;
        }
        if mini.weak_defs.contains(&name) {
            flags |= GlobalState::WEAK;
        }
        // A thunked function keeps its address, which the thunk holds.
        let thunk = thunks.get(&name).copied();
        flags &= !GlobalState::THUNK;
        if thunk.is_some() {
            flags |= GlobalState::THUNK;
        }
        globals.push(GlobalState {
            addr: thunk.unwrap_or_else(|| {
                bald_macho_reloc_target::final_addr(&mini.out_secs, &mini.placements, &mini.objects, def)
            }),
            definer: NonMaxU32::new(changed[obj.index()].index as u32),
            name: spelled,
            flags,
        });
    }
}

fn local_slots(
    state: &StateView<'_>,
    slots: &[bald_macho_incr_slots::NewSlots],
    gone: &rustc_hash::FxHashSet<usize>,
) -> bald_macho_incr_slots_state::local_slots::LocalSlots {
    let mut result = bald_macho_incr_slots_state::local_slots::LocalSlots::copy_from(state.encoded_local_slots());
    if !gone.is_empty() {
        result.retain_owners(|owner| !gone.contains(&(owner as usize)));
    }
    for slot in slots {
        if let NewSlots::Local(LocalSlot { source: LocalSource::Symbol { owner, new_cell: true, .. }, got, .. }) = slot
        {
            result.push(bald_macho_incr_slots_state::local_slots::LocalSlot { object: *owner, slot: got.at });
        }
    }
    result
}

fn selectors(mini: &Mini, object: usize) -> bald_macho_incr_slots_state::selector_refs::SelectorRefs {
    bald_macho_incr_refs::slots::selectors(
        &mini.objects,
        &mini.placements,
        &mini.object_names,
        &mini.imports.objc_stub,
        object,
    )
}
#[inline(always)]
fn selector_edits<'a>(
    previous: impl Iterator<Item = Option<usize>>,
    removed: &[usize],
    recorded: impl Fn(usize) -> bald_macho_incr_slots_state::selector_refs::Runs<'a>,
    selectors: impl Fn(usize) -> bald_macho_incr_slots_state::selector_refs::SelectorRefs,
    mut emit: impl FnMut(u64, i64),
) {
    for (oi, old) in previous.enumerate() {
        let next = selectors(oi);
        if let Some(old) = old {
            let runs = recorded(old);
            if same_selectors(next.encoded(), runs.encoded()) {
                continue;
            }
            for stub in runs.values() {
                emit(stub, -1);
            }
        }
        for stub in next.values() {
            emit(stub, 1);
        }
    }
    for &old in removed {
        for stub in recorded(old).values() {
            emit(stub, -1);
        }
    }
}

#[inline(always)]
fn same_selectors(a: &[u8], b: &[u8]) -> bool {
    a == b
}

pub fn selector_deltas(mini: &Mini, state: &StateView<'_>) -> rustc_hash::FxHashMap<u64, i64> {
    let mut delta = rustc_hash::FxHashMap::default();
    if mini.imports.objc_stub.is_empty()
        && mini.old.recorded().chain(&mini.removed).all(|&old| state.encoded_selector_refs(old).is_empty())
    {
        return delta;
    }
    selector_edits(
        mini.old.previous(),
        &mini.removed,
        |old| state.encoded_selector_refs(old),
        |oi| selectors(mini, oi),
        |stub, change| *delta.entry(stub).or_default() += change,
    );
    delta.retain(|_, value| *value != 0);
    delta
}

/// The image's imports after the patch: its old ones, with any entries
/// they gained, then the new ones.
fn imports_after(
    state: &StateView<'_>,
    mini: &Mini,
    slots: &[bald_macho_incr_slots::NewSlots],
) -> Vec<bald_macho_incr_state::ImportState> {
    #[derive(Default)]
    struct Gain {
        stub: Option<u64>,
        got: Option<u64>,
        tlv: Option<u64>,
        objc: Option<bald_macho_incr_slots_state::objc_slots::ObjcSlot>,
    }
    let mut gained: rustc_hash::FxHashMap<&[u8], Gain> = rustc_hash::FxHashMap::default();
    for slot in slots {
        match slot {
            NewSlots::Objc { added: objc, .. } => {
                gained.entry(&objc.name).or_default().objc = Some(bald_macho_incr_slots_state::objc_slots::ObjcSlot {
                    stub: objc.stub,
                    selref: objc.selref,
                    string: objc.string,
                    span: objc.span,
                    users: Default::default(),
                });
            }
            NewSlots::Import(import) => {
                let gain = gained.entry(&import.name).or_default();
                match import.kind {
                    bald_macho_incr_slots::Cell::Tlv => {
                        gain.tlv = Some(import.got.at);
                        gain.got.get_or_insert(import.got.at);
                    }
                    bald_macho_incr_slots::Cell::Regular { stub } => {
                        gain.got = Some(import.got.at);
                        if stub.is_some() {
                            gain.stub = stub;
                        }
                    }
                }
            }
            NewSlots::Local(_) => {}
        }
    }
    let held = bald_macho_incr_stale::names_of(&mini.objects, &mini.unreached, &mini.object_names);
    let mut imports: Vec<bald_macho_incr_state::ImportState> = (state.imports())
        .map(|import| {
            let slot = gained.get(import.name.as_bytes());
            bald_macho_incr_state::ImportState {
                name: import.name.to_owned(),
                kind: if let Some(selector) = slot.and_then(|gain| gain.objc).or(import.objc()) {
                    bald_macho_incr_state::ImportKind::Selector(selector)
                } else {
                    bald_macho_incr_state::ImportKind::Ordinary {
                        ordinal: mini
                            .names
                            .find(import.name.as_bytes())
                            .and_then(|name| mini.import_ordinal.get(&name))
                            .map_or(import.ordinal(), |ordinal| ordinal.raw()),
                        weak: import.weak(),
                        weak_definition: import.weak_definition(),
                        held: import.held()
                            || mini.names.find(import.name.as_bytes()).is_some_and(|name| held.contains(&name)),
                        stub: slot.and_then(|slot| slot.stub).or(import.stub()),
                    }
                },
                got: slot.and_then(|slot| slot.got).or(import.got),
                tlv: slot.and_then(|slot| slot.tlv).or(import.tlv),
            }
        })
        .collect();
    let mut seen = rustc_hash::FxHashSet::default();
    let unknown = slots.iter().filter_map(|slot| match slot {
        NewSlots::Import(import) if !import.known => Some((import.name.as_slice(), import.ordinal, import.weak)),
        NewSlots::Objc { known: false, added } => Some((added.name.as_slice(), 0, false)),
        NewSlots::Import(_) | NewSlots::Objc { .. } | NewSlots::Local(_) => None,
    });
    imports.extend(unknown.filter(|&(name, _, _)| seen.insert(name)).map(|(name, ordinal, weak)| {
        let gain = &gained[name];
        bald_macho_incr_state::ImportState {
            name: String::from_utf8_lossy(name).into_owned(),
            kind: gain.objc.map_or(
                bald_macho_incr_state::ImportKind::Ordinary {
                    ordinal,
                    weak,
                    weak_definition: false,
                    held: false,
                    stub: gain.stub,
                },
                bald_macho_incr_state::ImportKind::Selector,
            ),
            got: gain.got,
            tlv: gain.tlv,
        }
    }));
    // Data-only and dead-only declarations take no slot but still belong to
    // the next patch's library-policy reference table.
    for &name in mini.import_ordinal.keys() {
        let spelled = String::from_utf8_lossy(mini.names.get(name)).into_owned();
        if state.import(&spelled).is_some() || gained.contains_key(spelled.as_bytes()) {
            continue;
        }
        imports.push(bald_macho_incr_state::ImportState {
            name: spelled,
            kind: bald_macho_incr_state::ImportKind::Ordinary {
                weak_definition: false,
                held: false,
                ordinal: mini.import_ordinal.get(&name).map_or(0, |ordinal| ordinal.raw()),
                weak: if mini.imports.names.contains(&name) {
                    mini.weak_imports.contains(&name)
                } else {
                    mini.declared_imports.get(&name).copied().unwrap_or(false)
                },
                stub: None,
            },
            got: None,
            tlv: None,
        });
    }
    let delta = selector_deltas(mini, state);
    for import in &mut imports {
        if let bald_macho_incr_state::ImportKind::Selector(meta) = &mut import.kind {
            let count = i64::from(meta.users.live) + delta.get(&meta.stub).copied().unwrap_or(0);
            let count = u32::try_from(count).expect("selector users underflow");
            meta.users = bald_macho_incr_slots_state::objc_slots::Users::selectors(count);
        }
    }
    imports
}

/// The weak names a changed object holds a copy of, and whether its copy
/// is hidden.
fn mini_weak_copies(mini: &Mini, object: usize) -> Vec<(String, bool)> {
    (bald_macho_live_roots::weak_copies(&mini.objects[object]))
        .map(|(index, hidden)| {
            let name = mini.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, index));
            (String::from_utf8_lossy(mini.names.get(name)).into_owned(), hidden)
        })
        .collect()
}

/// The recorded imports the changed objects refer to, each object's by
/// itself: whether from code the link keeps, and whether strongly.
pub fn mini_import_uses(par: &bald_par::Par, mini: &Mini, state: &StateView<'_>) -> Vec<(usize, bool, bool)> {
    use rayon::prelude::*;
    let uses: Vec<Vec<_>> = (par.into_iter(0..mini.objects.len()))
        .map(|object| {
            let (refs, weak, dead) = mini_refs(mini, object);
            (refs.iter())
                .filter_map(|name| {
                    let import = state.import_index(name)?;
                    Some((import, dead.binary_search(name).is_err(), weak.binary_search(name).is_err()))
                })
                .collect()
        })
        .collect();
    uses.concat()
}

/// The names a changed object refers to without defining them.
pub fn mini_refs(mini: &Mini, object: usize) -> (Vec<String>, Vec<String>, Vec<String>) {
    let (mut refs, mut weak) = bald_macho_incr_import_strength::references::<true>(&mini.objects[object], |index| {
        let name = mini.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, index));
        (!mini.imports.objc_stub.contains_key(&name))
            .then(|| String::from_utf8_lossy(mini.names.get(name)).into_owned())
    });
    let placed = |atom| mini.placements.get(bald_macho_ids::AtomId::from_indices_unchecked(object, atom)).is_some();
    let name = |symbol| {
        mini.names.get(mini.object_names.get(bald_macho_ids::InputSymbolId::from_indices_unchecked(object, symbol)))
    };
    // What dead code refers to keeps nothing: a later edit may take the
    // last real use of it.
    let reached = |atom| placed(atom) && !mini.unreached.contains(&(object, atom));
    let mut dead = if mini.dead_strip {
        bald_macho_incr_import_strength::dead_references(&mini.objects[object], &refs, reached, name)
    } else {
        bald_macho_incr_import_strength::dropped_references(&mini.objects[object], &refs, placed, name)
    };
    let has_selectors = !selectors(mini, object).is_empty();
    if has_selectors {
        dead.retain(|name| name != "_objc_msgSend");
    }
    bald_macho_incr_refs::slots::objc_references(&mut refs, &mut weak, has_selectors);
    (refs, weak, dead)
}

/// The plain-byte coordinates of the objects this patch placed, which
/// moved: those of its changed objects and of any it re-placed with them.
/// The others' atoms stay where they were, and so do their coordinates,
/// so a same-size edit after this patch can still copy bytes in place.
pub fn replace_placed_records(snapshot: &mut Snapshot, mini: &Mini) {
    // Bytes a plain patch may not rewrite: an atom another's copy was
    // folded into, and a function other code reaches through a jump at the
    // address it left. Whether that jump may stay depends on the body (a
    // body that reads its own address must be at its public one), which
    // only the placer judges; a full link leaves no such jumps.
    let mut targets: Vec<u64> = mini.thunks.iter().map(|thunk| thunk.target).collect();
    targets.sort_unstable();
    let thunked = |atom: &bald_macho_incr_state::AtomState| {
        let first = targets.partition_point(|&target| target < atom.addr);
        targets.get(first).is_some_and(|&target| target < atom.addr + atom.size.max(1))
    };
    let shared: rustc_hash::FxHashSet<(usize, usize)> = (mini.placed.iter())
        .filter(|(_, _, atom)| atom.shared || thunked(atom))
        .map(|&(object, atom, _)| (object, atom))
        .collect();
    // Each object's member, by its name in the link; a name two members
    // share stays unpatchable, as a full link records it.
    let mut members: rustc_hash::FxHashMap<String, Option<&mut ObjectRecord>> = rustc_hash::FxHashMap::default();
    for file in &mut snapshot.files {
        let (path, archive) = (&file.path, file.archive);
        for member in &mut file.members {
            let MemberKind::Linked(object) = &mut member.kind else {
                continue;
            };
            let name = if archive { format!("{path}({})", member.name) } else { path.clone() };
            members.entry(name).and_modify(|found| *found = None).or_insert(Some(object));
        }
    }
    let mut counts: rustc_hash::FxHashMap<&str, usize> = rustc_hash::FxHashMap::default();
    for object in &mini.objects {
        *counts.entry(object.name.as_str()).or_default() += 1;
    }
    for (index, object) in mini.objects.iter().enumerate() {
        let Some(Some(record)) = members.get_mut(object.name.as_str()) else {
            continue;
        };
        **record = if counts[object.name.as_str()] > 1 {
            ObjectRecord { structure: None, sections: Vec::new() }
        } else {
            bald_macho_patch_snapshot::record::placed_object_record(object, |atom| {
                use bald_macho_patch_snapshot::record::AtomPlacement;
                let id = bald_macho_ids::AtomId::from_indices_unchecked(index, atom);
                let Some(placement) = mini.placements.get(id) else { return AtomPlacement::Unplaced };
                let section = mini.out_secs.get(placement.out_sec.index());
                AtomPlacement::at(section.map(|s| u64::from(s.offset) + placement.offset), || {
                    shared.contains(&(index, atom))
                })
            })
        };
    }
}

#[test]
fn unchanged_selectors_emit_no_edits() {
    use bald_macho_incr_slots_state::selector_refs::{Runs, SelectorRefs};
    let previous = SelectorRefs::from_values([2, 4, 6, 9, 13].into_iter());
    let runs = Runs::parse(previous.encoded()).unwrap();
    selector_edits([Some(0)].into_iter(), &[], |_| runs, |_| SelectorRefs::copy_from(runs), |_, _| panic!("unchanged"));
}
