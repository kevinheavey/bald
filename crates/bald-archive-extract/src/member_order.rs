use crate::{Frontier, IdState, SymbolIds};
use anyhow::Result;
use rustc_hash::FxHashSet;
use std::{cmp::Reverse, collections::BinaryHeap};
type Member = (usize, u64);
type Key = (u64, usize, usize, u64, usize);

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
    I: IntoIterator<Item = usize>,
    F: FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
    S: SymbolIds,
{
    anyhow::ensure!(state.can_extend(), "cannot extend unresolved archive claims");
    state.add_definitions(defined)?;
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
    queue: BinaryHeap<Reverse<Key>>,
    roots: Vec<Key>,
    pending: Vec<usize>,
    pulled: FxHashSet<Member>,
}

impl ScheduledMembers {
    #[inline]
    pub fn add_roots(
        &mut self,
        state: &mut IdState,
        roots: impl IntoIterator<Item = usize>,
        definer: &mut impl FnMut(usize) -> Option<Member>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
    ) -> Result<()> {
        self.queue.extend(self.roots.drain(..).map(Reverse));
        for id in roots {
            if state.reference(id)?
                && !state.is_defined(id)
                && let Some((archive, offset)) = definer(id)
            {
                self.roots.push((schedule((archive, offset), id), 0, archive, offset, id));
                self.pending.push(id);
            }
        }
        self.roots.sort_unstable_by(|a, b| b.cmp(a));
        Ok(())
    }

    #[inline]
    pub fn next_event(&self) -> Option<u64> {
        let root = self.roots.last().map(|key| key.0);
        let queued = self.queue.peek().map(|Reverse(key)| key.0);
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
        definer: &mut impl FnMut(usize) -> Option<Member>,
        load: &mut impl FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
    ) -> Result<bool> {
        self.step_with_retry(state, definer, load, schedule, |_, _, _| None, |_, _| None)
    }

    /// Allow a format to continue an unresolved claim at another member than
    /// the given ones, which were read.
    /// `after`: the next member of the archive being read that provides a
    /// name one of its members asks for, where `definer` names an earlier one.
    #[inline]
    pub fn step_with_retry<S: SymbolIds>(
        &mut self,
        state: &mut IdState,
        definer: &mut impl FnMut(usize) -> Option<Member>,
        load: &mut impl FnMut(Member, &usize, &Frontier<'_>) -> Result<S>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
        mut retry: impl FnMut(usize, Member, &FxHashSet<Member>) -> Option<Member>,
        mut after: impl FnMut(usize, Member) -> Option<Member>,
    ) -> Result<bool> {
        let next = if self.roots.last().is_some_and(|root| self.queue.peek().is_none_or(|member| *root <= member.0)) {
            self.roots.pop()
        } else {
            self.queue.pop().map(|Reverse(entry)| entry)
        };
        let Some((event, pass, archive, offset, name)) = next else { return Ok(false) };
        if state.is_defined(name) {
            return Ok(true);
        }
        let member = (archive, offset);
        if !self.pulled.insert(member) {
            if !state.is_defined(name) {
                self.claim_or_retry(state, name, member, (event, pass), &mut retry, schedule);
            }
            return Ok(true);
        }
        let symbols = load(member, &name, &state.frontier(&self.pending, event).with_pass(pass))?;
        state.add_definitions(symbols.defined().iter().copied())?;
        if !state.is_defined(name) {
            self.claim_or_retry(state, name, member, (event, pass), &mut retry, schedule);
        }
        for &id in symbols.undefined() {
            if state.reference(id)?
                && !state.is_defined(id)
                && let Some(mut member) = definer(id)
            {
                let next_event = schedule(member, id);
                let next_pass = if next_event == event && member.0 == archive {
                    if member.1 < offset
                        && let Some(next) = after(id, (archive, offset))
                    {
                        member = next;
                    }
                    pass + usize::from(member.1 < offset)
                } else {
                    0
                };
                self.queue.push(Reverse((next_event, next_pass, member.0, member.1, id)));
                self.pending.push(id);
            }
        }
        Ok(true)
    }

    #[inline]
    fn claim_or_retry(
        &mut self,
        state: &mut IdState,
        name: usize,
        member: Member,
        (event, pass): (u64, usize),
        retry: &mut impl FnMut(usize, Member, &FxHashSet<Member>) -> Option<Member>,
        schedule: &mut impl FnMut(Member, usize) -> u64,
    ) {
        if let Some(next) = retry(name, member, &self.pulled) {
            let next_event = schedule(next, name);
            let next_pass =
                if next_event == event && next.0 == member.0 { pass + usize::from(next.1 < member.1) } else { 0 };
            self.queue.push(Reverse((next_event, next_pass, next.0, next.1, name)));
        } else {
            state.claim(name);
        }
    }

    pub fn into_pulled(self) -> FxHashSet<Member> {
        self.pulled
    }
}
