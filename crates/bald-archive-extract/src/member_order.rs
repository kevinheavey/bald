use crate::{Frontier, IdState, SymbolIds};
use anyhow::Result;
use rustc_hash::FxHashSet;
use std::{cmp::Reverse, collections::BinaryHeap};
type Member = (usize, u64);
type Key = (u64, usize, usize, u64, usize);
/// The defining member and an earlier import member with only an IAT symbol.
/// The IAT ID fits in the COFF name table's compact representation.
pub type Selection = (Member, Option<(Member, u32)>);

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Demand {
    Reference,
    Forced,
    Import(u32),
}

/// Walk ordinary archives in command-line order.
pub fn extend<D, I, F, S>(
    mut state: IdState,
    defined: D,
    roots: I,
    mut definer: impl FnMut(usize) -> Option<Member>,
    mut load: F,
) -> Result<(FxHashSet<Member>, IdState)>
where
    D: IntoIterator<Item = usize>,
    I: IntoIterator<Item = (usize, bool)>,
    F: FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
    S: SymbolIds,
{
    anyhow::ensure!(state.can_extend(), "cannot extend unresolved archive claims");
    state.add_definitions(defined)?;
    let mut definer = |id| definer(id).map(|member| (member, None));
    let mut members = ScheduledMembers::default();
    let mut schedule = |member: Member, _| member.0 as u64;
    members.add_roots(&mut state, roots, &mut definer, &mut schedule)?;
    while members.step(&mut state, &mut definer, &mut load, &mut schedule)? {}
    Ok((members.into_pulled(), state))
}

/// Continue extraction in archive/map order. A newly referenced member before
/// the current cursor waits for the next pass over that archive; a later one
/// joins this pass. Sorted roots merge with a heap of dynamic references.
#[derive(Default)]
pub struct ScheduledMembers {
    queue: BinaryHeap<Reverse<(Key, Demand)>>,
    roots: Vec<(Key, Demand)>,
    pending: Vec<usize>,
    pulled: FxHashSet<Member>,
}

impl ScheduledMembers {
    #[inline]
    pub fn add_roots(
        &mut self,
        state: &mut IdState,
        roots: impl IntoIterator<Item = (usize, bool)>,
        definer: &mut impl FnMut(usize) -> Option<Selection>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
    ) -> Result<()> {
        self.queue.extend(self.roots.drain(..).map(Reverse));
        for (id, force) in roots {
            if state.reference(id)?
                && (force || !state.is_defined(id))
                && let Some((member, earlier)) = definer(id)
            {
                if let Some(((archive, offset), slot)) = earlier {
                    self.roots.push(((schedule((archive, offset), id), 0, archive, offset, id), Demand::Import(slot)));
                }
                let demand = if force && earlier.is_none() { Demand::Forced } else { Demand::Reference };
                self.roots.push(((schedule(member, id), 0, member.0, member.1, id), demand));
                self.pending.push(id);
            }
        }
        self.roots.sort_unstable_by(|a, b| b.cmp(a));
        Ok(())
    }

    #[inline]
    pub fn next_event(&self) -> Option<u64> {
        let root = self.roots.last().map(|entry| (entry.0).0);
        let queued = self.queue.peek().map(|Reverse(entry)| (entry.0).0);
        match (root, queued) {
            (Some(root), Some(queued)) => Some(root.min(queued)),
            (root, queued) => root.or(queued),
        }
    }

    /// Consume one scheduled claim so callers can interleave ordinary inputs.
    /// Returns false when both queues are exhausted.
    #[inline]
    pub fn step<S: SymbolIds>(
        &mut self,
        state: &mut IdState,
        definer: &mut impl FnMut(usize) -> Option<Selection>,
        load: &mut impl FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
    ) -> Result<bool> {
        let next = if self.roots.last().is_some_and(|root| self.queue.peek().is_none_or(|member| *root <= member.0)) {
            self.roots.pop()
        } else {
            self.queue.pop().map(|Reverse(entry)| entry)
        };
        let Some(((event, pass, archive, offset, name), demand)) = next else { return Ok(false) };
        if demand != Demand::Forced && state.is_defined(name) {
            return Ok(true);
        }
        let name = if let Demand::Import(slot) = demand {
            let slot = slot as usize;
            if state.is_defined(slot) {
                return Ok(true);
            }
            slot
        } else {
            name
        };
        let member = (archive, offset);
        if !self.pulled.insert(member) {
            if !state.is_defined(name) {
                state.claim(name);
            }
            return Ok(true);
        }
        let symbols = load(member, &name, &state.frontier(&self.pending, event).with_pass(pass))?;
        state.add_definitions(symbols.defined().iter().copied())?;
        if !state.is_defined(name) {
            state.claim(name);
        }
        for &id in symbols.undefined() {
            if state.reference(id)?
                && !state.is_defined(id)
                && let Some((member, earlier)) = definer(id)
            {
                let mut enqueue = |member: Member, demand| {
                    let next_event = schedule(member, id);
                    let next_pass = if next_event == event && member.0 == archive {
                        pass + usize::from(member.1 < offset)
                    } else {
                        0
                    };
                    self.queue.push(Reverse(((next_event, next_pass, member.0, member.1, id), demand)));
                };
                if let Some((member, slot)) = earlier {
                    enqueue(member, Demand::Import(slot));
                }
                enqueue(member, Demand::Reference);
                self.pending.push(id);
            }
        }
        Ok(true)
    }
    pub fn into_pulled(self) -> FxHashSet<Member> {
        self.pulled
    }
}
