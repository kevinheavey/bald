//! Whether an edit can change the order in which archive members load, in
//! an image where that order shows.
//!
//! A full link loads a member at the first reference to a name it defines.
//! The order decides which of several weak copies wins, and in which order
//! the members' initializers run. A patch keeps both as they were, so it
//! must not follow an edit that makes a member such a thing depends on load
//! sooner or later.
use bald_macho_incr_state::{GlobalState, StateView};
use bald_macho_input::MachoObject;
use bald_macho_patch_snapshot::FileRecord;
use bald_macho_types::{S_INIT_FUNC_OFFSETS, S_MOD_INIT_FUNC_POINTERS, S_MOD_TERM_FUNC_POINTERS, SECTION_TYPE};
use rustc_hash::{FxHashMap, FxHashSet};

/// A name whose first reference an edit moves, if what loads for it is in an
/// order that shows. `changed` holds each changed object's state index, and
/// the object as it is now; `removed`, the objects that are gone; `files`,
/// the link's inputs in order.
pub fn moved<'a>(
    state: &StateView<'a>,
    files: &[FileRecord],
    changed: &[(usize, &MachoObject<'_>)],
    removed: &[usize],
) -> Option<&'a str> {
    let count = state.object_count();
    let member = |index: usize| {
        let name = if index < count { state.object_name(index) } else { "" };
        name.ends_with(')') && name.contains('(')
    };
    // Loose objects read before every archive.
    let first: FxHashSet<&str> = files.iter().take_while(|file| !file.archive).map(|file| file.path.as_str()).collect();
    let first: Vec<usize> = (0..count).filter(|&index| first.contains(state.object_name(index))).collect();
    let shows = Shows::new(state, member, &first, changed);
    if shows.is_empty() {
        return None;
    }
    let refs = |object: &MachoObject<'_>| -> FxHashSet<usize> {
        (object.symbols.iter())
            .filter(|symbol| !symbol.is_stab() && symbol.is_ext() && (symbol.is_undef() || symbol.is_common()))
            .filter_map(|symbol| state.global_index_bytes(object.sym_name(symbol)))
            .collect()
    };
    let gone = removed.iter().map(|&index| (index, FxHashSet::default()));
    let now: FxHashMap<usize, FxHashSet<usize>> =
        changed.iter().map(|&(index, object)| (index, refs(object))).chain(gone).collect();
    let mut edits = Vec::new();
    for (&index, now) in &now {
        let before: FxHashSet<usize> = if index < count { state.refs(index).collect() } else { FxHashSet::default() };
        // The state numbers objects in the order they were read. One a patch
        // added comes last there, wherever a full link would read it.
        let from = if index < count { index } else { 0 };
        edits.extend(before.symmetric_difference(now).map(|&global| (global, index, from)));
    }
    // A definition that went to another object: its references load that one.
    for &(index, object) in changed {
        let defined = (object.symbols.iter())
            .filter(|symbol| symbol.is_ext() && symbol.is_defined_sect() && !symbol.is_stab() && !symbol.is_weak_def());
        for global in defined.filter_map(|symbol| state.global_index_bytes(object.sym_name(symbol))) {
            if state.global_at(global).definer.is_some_and(|definer| definer.index() != index) {
                edits.push((global, count, 0));
            }
        }
    }
    let mut known: FxHashMap<usize, FxHashMap<usize, bool>> = FxHashMap::default();
    edits.retain(|&(global, _, from)| shows.reaches(global, from, known.entry(from).or_default()));
    if edits.is_empty() {
        return None;
    }
    // They make their references together: a name one of them refers to both
    // before and after the edit loads its member at the same point.
    let mut kept: FxHashSet<usize> = FxHashSet::default();
    let mut before: FxHashSet<usize> = FxHashSet::default();
    for index in &first {
        before.extend(state.refs(*index));
        match now.get(index) {
            Some(now) => kept.extend(now),
            None => kept.extend(state.refs(*index)),
        }
    }
    (edits.into_iter())
        .filter(|(global, index, _)| {
            !(first.binary_search(index).is_ok() && before.contains(global) && kept.contains(global))
        })
        .map(|(global, ..)| state.global_at(global).name)
        .min()
}

/// What the order of loading decides.
struct Shows<'s, 'a> {
    state: &'s StateView<'a>,
    /// Every weak name with several copies: the members that hold one.
    copies: FxHashMap<usize, Vec<usize>>,
    /// The members with code to run at startup or exit.
    ordered: Vec<usize>,
    /// The members that declare a common.
    commons: Vec<usize>,
    members: Vec<bool>,
    /// The loose objects read before every archive.
    first: &'s [usize],
}

impl<'s, 'a> Shows<'s, 'a> {
    fn new(
        state: &'s StateView<'a>,
        member: impl Fn(usize) -> bool,
        first: &'s [usize],
        changed: &[(usize, &MachoObject<'_>)],
    ) -> Self {
        let runs = running(state);
        let any = runs.contains(&true);
        let members: Vec<bool> = (0..state.object_count()).map(member).collect();
        let mut copies: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
        let (mut ordered, mut commons) = (Vec::new(), Vec::new());
        for index in (0..members.len()).filter(|&index| members[index]) {
            for (global, _) in state.weak_copies(index).filter(|&(global, _)| state.weak_copy_counts(global).0 > 1) {
                copies.entry(global).or_default().push(index);
            }
            for global in crate::contested::copies(state, index) {
                copies.entry(global).or_default().push(index);
            }
            if any && state.atoms(index).any(|atom| runs.get(atom.out_sec as usize) == Some(&true)) {
                ordered.push(index);
            }
            if state.object_commons(index) != 0 {
                commons.push(index);
            }
        }
        // An initializer the edit brings.
        for &(index, object) in changed {
            let gains = index >= members.len() || members[index] && !ordered.contains(&index);
            if gains && object.sections.iter().any(|section| self::runs(&section.sectname, section.flags)) {
                ordered.push(index);
            }
        }
        Shows { state, copies, ordered, commons, members, first }
    }

    fn is_empty(&self) -> bool {
        self.copies.is_empty() && self.ordered.len() < 2
    }

    /// The members read after `from` that may load for `global`.
    fn loads(&self, global: usize, from: usize) -> Vec<usize> {
        let record = self.state.global_at(global);
        let mut loads = self.copies.get(&global).cloned().unwrap_or_default();
        if record.flags & GlobalState::COMMON != 0 {
            loads.extend(&self.commons);
        }
        loads.extend(record.definer.map(|definer| definer.index()));
        // One read before the object that refers to it had loaded.
        loads.retain(|&index| index > from && self.members.get(index) == Some(&true));
        loads
    }

    /// Whether the members a reference to `global` loads, and those they
    /// load in turn, hold something whose order shows among what a link
    /// reads after `from`. An edit can change thousands of references that
    /// load the same members: `known` tells of some whether they do so.
    fn reaches(&self, global: usize, from: usize, known: &mut FxHashMap<usize, bool>) -> bool {
        let mut queue: Vec<(usize, usize)> = self.loads(global, from).into_iter().map(|index| (index, index)).collect();
        // Each member with the one that loaded it first.
        let mut seen: FxHashMap<usize, usize> = FxHashMap::default();
        let ordered = self.ordered.iter().filter(|&&index| index > from).count() > 1;
        while let Some((index, by)) = queue.pop() {
            if seen.contains_key(&index) || known.get(&index) == Some(&false) {
                continue;
            }
            seen.insert(index, by);
            // A winner read earlier stays the winner.
            let wins_later = |global: usize| {
                self.copies.contains_key(&global)
                    && (self.state.global_at(global).definer.map(|definer| definer.index()))
                        .is_some_and(|definer| definer > from && self.first.binary_search(&definer).is_err())
            };
            if known.contains_key(&index)
                || ordered && self.ordered.contains(&index)
                || self.state.weak_copies(index).any(|(global, _)| wins_later(global))
            {
                // So do those on the way to it.
                let mut at = index;
                known.insert(at, true);
                while let Some(&by) = seen.get(&at).filter(|&&by| by != at) {
                    known.insert(by, true);
                    at = by;
                }
                return true;
            }
            for global in self.state.refs(index) {
                queue.extend(self.loads(global, from).into_iter().map(|to| (to, index)));
            }
        }
        known.extend(seen.into_keys().map(|index| (index, false)));
        false
    }
}

/// Whether an object's entries of such a section are no longer in the order
/// it has them, or one is where another object's was. `placed` holds the
/// output section and address of each entry an object places, in the
/// object's order; `old`, those it had.
pub fn reordered(
    state: &StateView<'_>,
    placed: impl IntoIterator<Item = (usize, u32, u64)>,
    old: impl Fn(usize, u32, u64) -> bool,
) -> bool {
    let runs = running(state);
    let mut last: FxHashMap<(usize, u32), u64> = FxHashMap::default();
    placed.into_iter().any(|(object, section, address)| {
        runs[section as usize]
            && (!old(object, section, address)
                || last.insert((object, section), address).is_some_and(|before| before > address))
    })
}

/// Whether each output section [`runs`].
fn running(state: &StateView<'_>) -> Vec<bool> {
    (0..state.section_count())
        .map(|index| {
            let section = state.section(index);
            runs(&section.sectname, section.flags)
        })
        .collect()
}

/// Whether the order of a section's contributions is the order something
/// runs in: initializers, terminators, `+load` methods and categories.
fn runs(sectname: &str, flags: u32) -> bool {
    matches!(flags & SECTION_TYPE, S_MOD_INIT_FUNC_POINTERS | S_MOD_TERM_FUNC_POINTERS | S_INIT_FUNC_OFFSETS)
        || matches!(sectname, "__objc_nlclslist" | "__objc_nlcatlist" | "__objc_catlist")
}
