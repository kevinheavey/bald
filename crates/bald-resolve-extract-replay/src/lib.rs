//! The last walk in GNU ld's scan order, for a next one that would repeat it.
//!
//! Each round of `--as-needed` libraries that activate has the members
//! selected again, since an active library's definitions may answer what
//! drew a member in. Often they answer nothing the walk asks. The next walk
//! is set up in full all the same, and where it would start from what the
//! last one started from, it takes that one's end instead of walking.
//!
//! A walk reads the inputs, the seeds and the names' table, which no round
//! changes, and these, which are compared:
//! - the members' resolved symbols, where an active library's names are gone;
//! - its first references and their causes, with the states the seeds'
//!   definitions gave (which setup makes anew from the seeds alone);
//! - in [`Chosen`], what [`Chosen::starts_as`] compares.
use bald_resolve_extract_chosen::Chosen;
use bald_resolve_extract_members::{ResolvedMembers, Rows};
use bald_resolve_extract_queue::{Cause, QueueEntry};
use bald_resolve_extract_worklist::Worklist;
use bald_resolve_lazy_table::LazyTable;
use rayon::prelude::*;
use std::sync::atomic::Ordering::Relaxed;

#[cfg(test)]
mod tests;

#[derive(Default)]
pub struct Memo<'link, 'table> {
    /// What the last walk started from, if it can be repeated.
    start: Option<Start<'link, 'table>>,
    rows: Option<Rows<'table>>,
    end: Option<End<'link>>,
}

type Start<'link, 'table> = (Vec<QueueEntry<'table>>, Vec<Cause<'link>>);

struct End<'link> {
    chosen: Chosen<'link>,
    live: Vec<bool>,
    order: Vec<usize>,
    load_at: Vec<(usize, usize)>,
    states: Vec<[u8; 2]>,
}

impl<'link, 'table> Memo<'link, 'table> {
    /// Keep the end of the last walk, before its table states are reset.
    pub fn keep(
        &mut self,
        par: &bald_par::Par,
        lazy: &LazyTable,
        chosen: Chosen<'link>,
        (live, order, load_at): (&[bool], &[usize], &[(usize, usize)]),
    ) {
        self.end = (self.start.is_some() && self.rows.is_some()).then(|| End {
            chosen,
            live: live.to_vec(),
            order: order.to_vec(),
            load_at: load_at.to_vec(),
            states: save(par, lazy),
        });
    }

    /// The next walk reads `resolved`: drop the kept end if the last read others.
    pub fn compare_rows(&mut self, par: &bald_par::Par, resolved: &ResolvedMembers<'_, 'link, 'table>) {
        if self.end.is_some() && !self.rows.as_ref().is_some_and(|rows| resolved.same_rows(par, rows)) {
            self.end = None;
        }
    }

    /// The rows of the walk that just ended, for [`Self::compare_rows`].
    pub fn walked_rows(&mut self, resolved: ResolvedMembers<'_, 'link, 'table>) {
        self.rows = resolved.into_rows();
    }

    /// Before the first round of a walk: take the kept end if the walk would
    /// repeat it. `repeatable` says that nothing outside of what is compared
    /// bears on the walk, nor what follows a round on its `Chosen`.
    pub fn resume(
        &mut self,
        par: &bald_par::Par,
        worklist: &mut Worklist<'link, 'table>,
        chosen: &mut Chosen<'link>,
        repeatable: bool,
    ) -> bool {
        let last = self.start.take();
        let end = self.end.take();
        if !repeatable {
            return false;
        }
        let same = last.is_some_and(|(queue, causes)| queue == worklist.queue && causes == worklist.causes);
        self.start = Some((worklist.queue.clone(), worklist.causes.clone()));
        let Some(end) = end.filter(|end| same && chosen.starts_as(&end.chosen)) else {
            return false;
        };
        restore(par, worklist.lazy, &end.states);
        *chosen = end.chosen;
        chosen.load_at = end.load_at;
        // Set by what follows a round, which is to come.
        (chosen.released_late, chosen.missed_late, chosen.released_needed) = (false, false, false);
        worklist.drawing = std::mem::take(&mut chosen.drawing);
        (worklist.live, worklist.order) = (end.live, end.order);
        worklist.queue.clear();
        worklist.causes.clear();
        true
    }

    /// The walk ended after this many rounds. Its end is the first round's
    /// only if that was the last.
    pub fn ended(&mut self, rounds: usize) {
        if rounds != 1 {
            self.start = None;
        }
    }
}

fn save(par: &bald_par::Par, lazy: &LazyTable) -> Vec<[u8; 2]> {
    par.iter(lazy.states()).map(|pair| [pair.regular.load(Relaxed), pair.shared.load(Relaxed)]).collect()
}

fn restore(par: &bald_par::Par, lazy: &LazyTable, saved: &[[u8; 2]]) {
    assert_eq!(lazy.states().len(), saved.len());
    par.iter(lazy.states()).zip(saved).for_each(|(pair, &[regular, shared])| {
        pair.regular.store(regular, Relaxed);
        pair.shared.store(shared, Relaxed);
    });
}
