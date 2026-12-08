//! link.exe's library search order. An unresolved reference from a member of
//! library L is searched for in L first, then in the libraries after L on
//! the command line, then in those from the start of the command line;
//! references from command-line objects are searched for from the first
//! library ("LINK input files" in Microsoft's documentation; LLD #193627).
//!
//! link.exe walks the libraries round and round, loading from each the
//! members that define a name still unresolved, until a whole round loads
//! nothing. Instead of rescanning, [`extend`] gives each pending name the
//! time at which that walk reaches the first library defining it, and loads
//! members in time order: a name that a member loaded in the meantime
//! defines (an import member defines its `__imp_` spelling too) pulls
//! nothing. Times count input slots, [`Libraries::period`] per round, so
//! which member loads depends only on the inputs.
use anyhow::Result;
use bald_archive_extract::{Frontier, IdState, SymbolIds};
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;
use std::hash::Hash;

/// Each name's definers in the libraries after the first that defines it,
/// one per library in command-line order, for the names several libraries
/// define.
#[derive(Clone, Default)]
pub struct Later {
    by_name: FxHashMap<usize, Vec<(usize, u64)>>,
}

impl Later {
    /// Record that `member` of a library at least as late as every one
    /// recorded before defines `id`, whose first definer is `first`.
    pub fn add(&mut self, id: usize, first: (usize, u64), member: (usize, u64)) {
        if member.0 == first.0 {
            return;
        }
        let list = self.by_name.entry(id).or_default();
        if list.last().is_none_or(|last| last.0 != member.0) {
            list.push(member);
        }
    }
}

/// The libraries' definers, by symbol ID, as members `(input slot, offset)`.
pub struct Libraries<'a> {
    /// The definer in the first library that defines each name.
    pub first: &'a [Option<(usize, u64)>],
    pub later: &'a Later,
    /// More than any input slot: the length of one round of the walk.
    pub period: u64,
}

impl Libraries<'_> {
    /// The member the walk loads for `id` when a reference to it arrives at
    /// time `from`, when it does, and whether the search went past the end
    /// of the command line to reach it.
    pub fn find(&self, id: usize, from: u64) -> Option<((usize, u64), u64, bool)> {
        let first = self.first.get(id).copied().flatten()?;
        let round = from - from % self.period;
        let at = (from % self.period) as usize;
        if first.0 >= at {
            return Some((first, round + first.0 as u64, false));
        }
        let later = self.later.by_name.get(&id).and_then(|later| later.iter().find(|member| member.0 >= at));
        Some(match later {
            Some(&member) => (member, round + member.0 as u64, false),
            None => (first, round + self.period + first.0 as u64, true),
        })
    }
}

/// Names queued for one later time, with their members and whether they
/// load even if defined.
type Queued<M> = (Vec<usize>, Vec<(M, bool)>);

/// Pending names in walk order: by time, then first queued first. Names
/// arrive at the time being taken or later, so whole times are queued
/// together and taken in order.
struct Pending<M> {
    /// The time being taken, its names (and their members, and whether they
    /// load even if defined), and the next to take.
    time: u64,
    names: Vec<usize>,
    members: Vec<(M, bool)>,
    next: usize,
    later: BTreeMap<u64, Queued<M>>,
}

impl<M: Copy> Pending<M> {
    fn push(&mut self, name: usize, member: M, time: u64, forced: bool) {
        if time == self.time && self.next < self.names.len() {
            self.names.push(name);
            self.members.push((member, forced));
        } else {
            let (names, members) = self.later.entry(time).or_default();
            names.push(name);
            members.push((member, forced));
        }
    }

    fn pop(&mut self) -> Option<(usize, M, u64, bool)> {
        if self.next == self.names.len() {
            let (time, (names, members)) = self.later.pop_first()?;
            (self.time, self.names, self.members, self.next) = (time, names, members, 0);
        }
        let (member, forced) = self.members[self.next];
        self.next += 1;
        Some((self.names[self.next - 1], member, self.time, forced))
    }

    /// The names still queued at the time being taken, for the loader's
    /// lookahead.
    fn names(&self) -> &[usize] {
        &self.names[self.next..]
    }
}

/// Continue a completed extraction with more roots and eager definitions,
/// loading members in link.exe's order. Each root carries whether it loads
/// its member even if `defined` holds it, and the time its reference
/// arrives (0 for a command-line object). `definer` gives the member a
/// reference arriving at a time selects and when it loads (see
/// [`Libraries::find`]); `load` parses a selected member, whose references
/// arrive at its load time.
pub fn extend<M, D, I, F, S>(
    mut state: IdState,
    defined: D,
    roots: I,
    mut definer: impl FnMut(usize, u64) -> Option<(M, u64)>,
    mut load: F,
) -> Result<(FxHashSet<M>, IdState)>
where
    M: Copy + Eq + Hash,
    D: IntoIterator<Item = usize>,
    I: IntoIterator<Item = (usize, bool, u64)>,
    F: FnMut(M, &usize, &Frontier<'_>) -> Result<S>,
    S: SymbolIds,
{
    anyhow::ensure!(state.can_extend(), "cannot extend unresolved archive claims");
    state.add_definitions(defined)?;
    let mut pending = Pending { time: 0, names: Vec::new(), members: Vec::new(), next: 0, later: BTreeMap::new() };
    for (id, forced, from) in roots {
        if state.reference(id)?
            && (forced || !state.is_defined(id))
            && let Some((member, time)) = definer(id, from)
        {
            pending.push(id, member, time, forced);
        }
    }
    let mut pulled = FxHashSet::default();
    while let Some((name, member, time, forced)) = pending.pop() {
        if !forced && state.is_defined(name) {
            continue;
        }
        if !pulled.insert(member) {
            // Another name claims an already selected member, but that
            // member did not define it. A restart may need to process it.
            if !state.is_defined(name) {
                state.claim(name);
            }
            continue;
        }
        let symbols = load(member, &name, &state.frontier(pending.names(), 0))?;
        state.add_definitions(symbols.defined().iter().copied())?;
        state.add_definitions(symbols.additional_defined().iter().copied())?;
        if !state.is_defined(name) {
            state.claim(name);
        }
        for &id in symbols.undefined() {
            if state.reference(id)?
                && !state.is_defined(id)
                && let Some((member, at)) = definer(id, time)
            {
                pending.push(id, member, at, false);
            }
        }
    }
    Ok((pulled, state))
}

#[cfg(test)]
mod tests;
