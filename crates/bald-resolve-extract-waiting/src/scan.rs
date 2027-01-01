//! GNU scan priorities. Only the current visit's references are kept in
//! order; those of later visits are collected, and sorted at their turn.

use bald_failure::Failure;
use bald_resolve_scan_order::Visit;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

/// The current visit's `(member, position)` ties, least first: those that
/// were waiting for it, sorted, and those that arrived since.
#[derive(Default)]
struct Ties {
    waited: std::vec::IntoIter<u64>,
    arrived: BinaryHeap<Reverse<u64>>,
}

impl Ties {
    fn new(mut ties: Vec<u64>) -> Self {
        ties.sort_unstable();
        Self { waited: ties.into_iter(), arrived: BinaryHeap::new() }
    }
    #[inline]
    fn is_empty(&self) -> bool {
        self.waited.as_slice().is_empty() && self.arrived.is_empty()
    }
    #[inline]
    fn peek(&self) -> Option<u64> {
        let arrived = self.arrived.peek().map(|tie| tie.0);
        match self.waited.as_slice().first() {
            Some(&waited) => Some(arrived.map_or(waited, |arrived| arrived.min(waited))),
            None => arrived,
        }
    }
    #[inline]
    fn pop(&mut self) -> Option<u64> {
        let least = self.peek()?;
        if self.waited.as_slice().first() == Some(&least) {
            self.waited.next();
        } else {
            self.arrived.pop();
        }
        Some(least)
    }
    fn into_unsorted(self) -> Vec<u64> {
        self.waited.chain(self.arrived.into_iter().map(|tie| tie.0)).collect()
    }
}

/// Exact `(visit, sweep, member, position)` order. Most references share a
/// visit, so finding it again moves only their member/position ties.
#[derive(Default)]
pub struct Waiting {
    priority: u128,
    current: Ties,
    /// Each later visit's place in `buckets`.
    later: BTreeMap<u128, usize>,
    buckets: Vec<Vec<u64>>,
    /// The later visit pushed to last: a member's references often share it.
    last: Option<(u128, usize)>,
}

impl Waiting {
    #[inline]
    pub fn push(&mut self, (visit, sweep): (Visit, u32), target: usize, position: usize) {
        let priority = visit.sweep_key(sweep);
        let tie = ((target as u64) << 32) | position as u64;
        if priority == self.priority {
            self.current.arrived.push(Reverse(tie));
        } else if let Some((last, bucket)) = self.last
            && last == priority
        {
            self.buckets[bucket].push(tie);
        } else {
            self.push_other(priority, tie);
        }
    }
    #[cold]
    #[inline(never)]
    fn push_other(&mut self, priority: u128, tie: u64) {
        if self.current.is_empty() && self.later.is_empty() {
            self.priority = priority;
            self.current.arrived.push(Reverse(tie));
        } else if priority < self.priority {
            // Preserve backward priorities too; no monotone-key assumption.
            if !self.current.is_empty() {
                let ties = std::mem::take(&mut self.current).into_unsorted();
                let previous = self.later.insert(self.priority, self.buckets.len());
                debug_assert!(previous.is_none());
                self.buckets.push(ties);
            }
            self.priority = priority;
            self.current.arrived.push(Reverse(tie));
        } else {
            let fresh = self.buckets.len();
            let bucket = *self.later.entry(priority).or_insert(fresh);
            if bucket == fresh {
                self.buckets.push(Vec::new());
            }
            self.buckets[bucket].push(tie);
            self.last = Some((priority, bucket));
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<(Visit, u32, usize)> {
        if self.current.is_empty() {
            self.refill().ok()?;
        }
        let tie = self.current.pop()?;
        let (visit, sweep) = Visit::from_sweep_key(self.priority);
        Some((visit, sweep, tie as u32 as usize))
    }
    /// Drop the current visit's next references while they are to `target`:
    /// popping them would only repeat this visit for a live member.
    #[inline]
    pub fn discard_current(&mut self, target: usize) {
        while self.current.peek().is_some_and(|tie| (tie >> 32) as usize == target) {
            self.current.pop();
        }
    }
    #[cold]
    #[inline(never)]
    fn refill(&mut self) -> Result<(), Failure> {
        let (priority, bucket) = self.later.pop_first().ok_or(Failure::Malformed)?;
        self.priority = priority;
        self.current = Ties::new(std::mem::take(&mut self.buckets[bucket]));
        self.last = self.last.filter(|&(last, _)| last != priority);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
