//! Names that several objects define, where a later definition won over a
//! weak or tentative one.
//!
//! What loaded a member is the first copy the link read, not the winner:
//! until it read the winner, a reference to the name asked the archives for
//! it. So such a name can load a member that lost, and a copy that lost can
//! keep a member out. A weak winner is the first copy, and shows this alone,
//! unless Apple's linkers find another copy better.
use bald_input_fingerprint::probe_hash;
use bald_macho_incr_slots_state::weak_rank;
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_patch_snapshot::Snapshot;
use rustc_hash::{FxHashMap, FxHashSet};

/// Whether a copy of `global` that lost may have been read first.
pub fn contested(state: &StateView<'_>, global: usize) -> bool {
    let flags = state.global_at(global).flags;
    flags & GlobalState::COMMON == 0
        && (flags & GlobalState::TENTATIVE != 0
            || flags & weak_rank::UNLIKE != 0
            || flags & GlobalState::WEAK == 0 && state.weak_copy_counts(global).0 != 0)
}

/// The contested names object `index` holds a copy of that did not win.
pub fn copies<'a>(state: &'a StateView<'_>, index: usize) -> impl Iterator<Item = usize> + 'a {
    (state.weak_copies(index).map(|(global, _)| global))
        .chain(state.tentative(index))
        .filter(move |&global| contested(state, global) && definer(state, global) != Some(index))
}

/// The contested names an archive member holds a copy of that did not win.
pub fn member_copies(state: &StateView<'_>) -> FxHashSet<usize> {
    (0..state.object_count()).filter(|&index| member(state, index)).flat_map(|index| copies(state, index)).collect()
}

/// The definitions an edit moves in link order, as `(global, object that had
/// one, object that has it now)`: where a changed object defines a name in
/// place of the changed or removed one that did, and where a loose object's
/// copy that did not win went, which leaves the winner's. `changed` holds
/// each changed object with the globals it defines now, sorted. Refuses to
/// change a copy that may decide what loads a member.
pub fn moved(
    state: &StateView<'_>,
    changed: &[(usize, &[usize])],
    removed: &[usize],
    member_copies: impl Fn(usize) -> bool,
) -> Result<Vec<(usize, usize, usize)>, String> {
    let positions: FxHashMap<_, _> = changed.iter().map(|&(index, now)| (index, now)).collect();
    let gone = |global: usize, old: usize| match positions.get(&old) {
        Some(now) => now.binary_search(&global).is_err(),
        None => removed.contains(&old),
    };
    let mut moved: Vec<_> = (changed.iter())
        .flat_map(|&(index, now)| now.iter().map(move |&global| (global, index)))
        .filter_map(|(global, new)| Some((global, definer(state, global)?, new)))
        .filter(|&(global, old, new)| old != new && gone(global, old))
        .collect();
    for (index, now) in changed.iter().copied().chain(removed.iter().map(|&index| (index, &[][..]))) {
        let before: Vec<usize> = if index < state.object_count() { copies(state, index).collect() } else { Vec::new() };
        for &global in before.iter().filter(|global| now.binary_search(global).is_err()) {
            // The state numbers objects in the order they were read: a copy
            // after the winner decided nothing.
            let Some(winner) = definer(state, global).filter(|&winner| winner > index) else { continue };
            if !member(state, index) {
                moved.push((global, index, winner));
            } else if !removed.contains(&index) {
                let name = state.global_at(global).name;
                return Err(format!("a linked archive member dropped a copy of {name}; selection must be replanned"));
            }
        }
        let gained = now.iter().filter(|&&global| contested(state, global) && definer(state, global) != Some(index));
        if let Some(&global) = gained.filter(|global| !before.contains(global)).find(|&&global| member_copies(global)) {
            return Err(format!("{} may change its archive selection", state.global_at(global).name));
        }
    }
    Ok(moved)
}

/// A member's name and the hashes of what it defines, if the link left it out.
type Offer<'m> = (&'m str, &'m [u64]);

/// A name with a common that another member of a changed archive is now the
/// first to define. A full link asks only the first one, and loads it if its
/// definition is data. `archives` holds each one's cached path and members.
pub fn asked_anew<'a, 'm>(
    state: &StateView<'a>,
    snapshot: &Snapshot,
    archives: impl Iterator<Item = (&'m str, Vec<Offer<'m>>)>,
) -> Option<&'a str> {
    let mut archives = archives.peekable();
    archives.peek()?;
    // Few programs have any, and then no name is hashed.
    let declares = |index| state.object_commons(index) != 0 || state.tentative(index).next().is_some();
    if !(0..state.object_count()).any(declares) {
        return None;
    }
    let commons: FxHashMap<u64, &'a str> = (0..state.global_count())
        .map(|index| state.global_at(index))
        .filter(|global| global.flags & (GlobalState::COMMON | GlobalState::TENTATIVE) != 0)
        .map(|global| (probe_hash(global.name.as_bytes()), global.name))
        .collect();
    archives
        .filter_map(|(path, now)| {
            let file = snapshot.files.iter().find(|file| file.path == path)?;
            let before = file.members.iter().map(|member| (member.name.as_str(), member.providers.as_slice()));
            let before = first_offers(before, &commons);
            let now = first_offers(now.into_iter(), &commons);
            let changed = |key: &u64| before.get(key).is_some_and(|member| member != &now[key]);
            now.keys().filter(|key| changed(key)).map(|key| commons[key]).min()
        })
        .min()
}

/// The first member that defines each of `commons`: its name, and which one
/// of that name it is.
fn first_offers<'m>(
    members: impl Iterator<Item = Offer<'m>>,
    commons: &FxHashMap<u64, &str>,
) -> FxHashMap<u64, (&'m str, usize)> {
    let mut named: FxHashMap<&str, usize> = FxHashMap::default();
    let mut first = FxHashMap::default();
    for (name, providers) in members {
        let nth = named.entry(name).or_default();
        *nth += 1;
        for key in providers.iter().filter(|key| commons.contains_key(key)) {
            first.entry(*key).or_insert((name, *nth));
        }
    }
    first
}

fn definer(state: &StateView<'_>, global: usize) -> Option<usize> {
    state.global_at(global).definer.map(|definer| definer.index())
}

fn member(state: &StateView<'_>, index: usize) -> bool {
    let name = if index < state.object_count() { state.object_name(index) } else { "" };
    name.ends_with(')') && name.contains('(')
}
