#![forbid(unsafe_code)]

//! Groups equal items of many lists by 128-bit hashes, in parallel, and gives
//! each group its first member in the lists' order.
//!
//! A large link has a hundred million such items, and its passes over them are
//! bound by what memory can move, not by its cores. So each list keeps its
//! hashes by shard from the start: gathering a shard's hashes from lists in
//! order, and scattering what was found out back to that order, moves several
//! times the hashes' own bytes. What is found out about an item goes where its
//! hash is, and every pass goes through its memory in order.

use bald_parallel_write::prefetch_read;
use rayon::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// Items with equal hashes are taken as equal: they must be good ones.
pub type Hash = u128;

const SHARDS: usize = 128;

/// How many items ahead of its turn an item's memory is fetched: tables of
/// all groups lie in no core's cache.
const AHEAD: usize = 8;

/// Which shard has `hash`: its top bits say.
#[inline]
fn shard(hash: Hash) -> u8 {
    const { assert!(SHARDS.is_power_of_two() && SHARDS <= 256) };
    (hash >> (Hash::BITS - SHARDS.ilog2())) as u8
}

/// A list's hashes.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct List {
    /// Each shard's hashes, in the items' order.
    hashes: Box<[Hash]>,
    /// Where each shard's end.
    ends: Box<[u32]>,
    /// Each item's shard.
    shards: Box<[u8]>,
}

impl List {
    /// The list of `count` items that have the hashes that `hash` gives.
    pub fn new(count: usize, hash: impl Fn(usize) -> Hash) -> Self {
        assert!(u32::try_from(count).is_ok(), "fewer than 2^32 items to a list");
        if count == 0 {
            return Self::default();
        }
        let shards: Box<[u8]> = (0..count).map(|item| shard(hash(item))).collect();
        let mut starts = [0u32; SHARDS];
        for &shard in &shards {
            starts[usize::from(shard)] += 1;
        }
        let mut next = 0;
        let ends = starts.iter_mut().map(|start| {
            let count = std::mem::replace(start, next);
            next += count;
            next
        });
        let ends = ends.collect();
        let mut hashes = vec![0; count].into_boxed_slice();
        for (item, &shard) in shards.iter().enumerate() {
            let at = &mut starts[usize::from(shard)];
            hashes[*at as usize] = hash(item);
            *at += 1;
        }
        Self { hashes, ends, shards }
    }

    pub fn len(&self) -> usize {
        self.shards.len()
    }

    pub fn is_empty(&self) -> bool {
        self.shards.is_empty()
    }

    fn start(&self, shard: usize) -> usize {
        if shard == 0 { 0 } else { self.ends[shard - 1] as usize }
    }

    /// Fetch what tells where a shard is.
    fn prefetch_place(&self, shard: usize) {
        self.ends.get(shard).into_iter().for_each(prefetch_read);
    }

    /// The hashes of a shard, and where the first of them is.
    fn shard(&self, shard: usize) -> (usize, &[Hash]) {
        if self.is_empty() {
            return (0, &[]);
        }
        let start = self.start(shard);
        (start, &self.hashes[start..self.ends[shard] as usize])
    }

    /// The shard of each item from `item` on, and where its hash is.
    fn places(&self, item: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        let mut next = [0u32; SHARDS];
        if !self.is_empty() {
            for (shard, next) in next.iter_mut().enumerate() {
                *next = self.start(shard) as u32;
            }
        }
        for &shard in &self.shards[..item] {
            next[usize::from(shard)] += 1;
        }
        self.shards[item..].iter().map(move |&shard| {
            let next = &mut next[usize::from(shard)];
            let at = *next as usize;
            *next += 1;
            (usize::from(shard), at)
        })
    }
}

/// The groups of a shard by hash: a slot has the hash and the group's number
/// in the shard, in the order of their first members.
struct Table {
    /// At most half are taken; the rest have `NONE`.
    slots: Vec<Slot>,
    count: u32,
}
/// Packed, as a shard's table should fit in a core's cache.
#[derive(Clone, Copy)]
#[repr(C, packed(4))]
struct Slot {
    hash: Hash,
    number: u32,
}
const NONE: u32 = u32::MAX;
const EMPTY: Slot = Slot { hash: 0, number: NONE };

impl Table {
    fn new() -> Self {
        Self { slots: vec![EMPTY; 1 << 10], count: 0 }
    }

    #[inline]
    fn prefetch(&self, hash: Hash) {
        prefetch_read(&self.slots[Self::first(hash) & (self.slots.len() - 1)]);
    }

    /// The slot to try first. Hashes may mark kinds of items in the lowest bit.
    fn first(hash: Hash) -> usize {
        (hash >> 1) as usize
    }

    /// The number of the group with `hash`, and whether this is its first
    /// member.
    #[inline]
    fn enter(&mut self, hash: Hash) -> (u32, bool) {
        let mask = self.slots.len() - 1;
        let mut at = Self::first(hash) & mask;
        loop {
            let slot = &mut self.slots[at];
            if slot.number == NONE {
                let number = self.count;
                *slot = Slot { hash, number };
                self.count += 1;
                if self.count as usize * 2 > self.slots.len() {
                    self.grow();
                }
                return (number, true);
            }
            if { slot.hash } == hash {
                return (slot.number, false);
            }
            at = (at + 1) & mask;
        }
    }

    #[cold]
    fn grow(&mut self) {
        let size = self.slots.len() * 2;
        let old = std::mem::replace(&mut self.slots, vec![EMPTY; size]);
        for slot in old.into_iter().filter(|slot| slot.number != NONE) {
            let mut at = Self::first(slot.hash) & (size - 1);
            while self.slots[at].number != NONE {
                at = (at + 1) & (size - 1);
            }
            self.slots[at] = slot;
        }
    }
}

/// An item's group: its shard, and its number there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Group {
    shard: u8,
    number: u32,
}

/// Set in an item's group number if it is the group's first member.
const IS_FIRST: u32 = 1 << 31;

/// The groups of the items of some lists.
pub struct Groups<'l> {
    lists: Vec<&'l List>,
    /// Where each list's numbers start.
    starts: Vec<usize>,
    /// Each item's group number, where its hash is in its list.
    numbers: Vec<AtomicU32>,
    /// How many groups each shard has.
    counts: Vec<u32>,
}

impl<'l> Groups<'l> {
    /// `None` for more items than are counted here.
    pub fn new(par: &bald_par::Par, lists: Vec<&'l List>) -> Option<Self> {
        let mut starts = Vec::with_capacity(lists.len());
        let mut total = 0usize;
        for list in &lists {
            starts.push(total);
            total = total.checked_add(list.len())?;
        }
        if total > IS_FIRST as usize {
            return None;
        }
        let numbers: Vec<AtomicU32> = par.into_iter(0..total).map(|_| AtomicU32::new(0)).collect();
        let counts = (par.into_iter(0..SHARDS))
            .map(|shard| {
                let mut table = Table::new();
                for (index, (list, &start)) in lists.iter().zip(&starts).enumerate() {
                    // A list has few hashes of a shard: fetch what the next
                    // ones need, too.
                    if let Some(next) = lists.get(index + 6) {
                        next.prefetch_place(shard);
                    }
                    if let Some(next) = lists.get(index + 3) {
                        let (at, hashes) = next.shard(shard);
                        hashes.first().into_iter().for_each(prefetch_read);
                        numbers.get(starts[index + 3] + at).into_iter().for_each(prefetch_read);
                    }
                    if let Some(next) = lists.get(index + 1) {
                        next.shard(shard).1.iter().take(AHEAD).for_each(|&hash| table.prefetch(hash));
                    }
                    let (at, hashes) = list.shard(shard);
                    for (position, (number, &hash)) in numbers[start + at..].iter().zip(hashes).enumerate() {
                        if let Some(&next) = hashes.get(position + AHEAD) {
                            table.prefetch(next);
                        }
                        let (found, first) = table.enter(hash);
                        number.store(found | if first { IS_FIRST } else { 0 }, Relaxed);
                    }
                }
                table.count
            })
            .collect();
        Some(Self { lists, starts, numbers, counts })
    }

    /// The groups of a list's items from `item` on, and whether each is its
    /// group's first member.
    pub fn of(&self, list: usize, item: usize) -> impl Iterator<Item = (Group, bool)> + '_ {
        let numbers = &self.numbers[self.starts[list]..];
        self.lists[list].places(item).map(move |(shard, at)| {
            let number = numbers[at].load(Relaxed);
            (Group { shard: shard as u8, number: number & !IS_FIRST }, number & IS_FIRST != 0)
        })
    }

    /// A value for each group, 0 at first.
    pub fn values(&self, par: &bald_par::Par) -> Values {
        let zeros = |&count: &u32| (0..count).map(|_| AtomicU32::new(0)).collect();
        Values(par.iter(&self.counts).map(zeros).collect())
    }
}

/// A value for each group, which its first member's owner sets.
pub struct Values(Vec<Vec<AtomicU32>>);

impl Values {
    #[inline]
    pub fn set(&self, group: Group, value: u32) {
        self.0[usize::from(group.shard)][group.number as usize].store(value, Relaxed);
    }

    #[inline]
    pub fn get(&self, group: Group) -> u32 {
        self.0[usize::from(group.shard)][group.number as usize].load(Relaxed)
    }

    /// The values of `groups`, in order. They lie anywhere, so each is fetched
    /// ahead of its turn.
    pub fn of(&self, groups: impl Iterator<Item = Group>) -> impl Iterator<Item = u32> {
        const NOWHERE: Group = Group { shard: 0, number: 0 };
        let mut groups = groups;
        let mut ahead = [NOWHERE; 2 * AHEAD];
        let (mut next, mut left) = (0, 0);
        let mut fetch = move || {
            let group = groups.next()?;
            prefetch_read(&self.0[usize::from(group.shard)][group.number as usize]);
            Some(group)
        };
        while left < ahead.len()
            && let Some(group) = fetch()
        {
            ahead[left] = group;
            left += 1;
        }
        std::iter::from_fn(move || {
            if left == 0 {
                return None;
            }
            let at = next % ahead.len();
            next += 1;
            let group = ahead[at];
            match fetch() {
                Some(group) => ahead[at] = group,
                None => left -= 1,
            }
            Some(self.get(group))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{Groups, Hash, List, Table};
    use std::collections::HashMap;

    /// Spreads `item` over all bits, invertibly.
    fn hash(item: u64) -> Hash {
        Hash::from(item).wrapping_mul(0x9e37_79b9_7f4a_7c15_f39c_c060_5ced_c835)
    }

    #[test]
    fn items_group_with_the_first_equal_one() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let items = |list: u64| (0..list * 97 % 1500).map(move |at| (list * 31 + at * at) % 5000);
            let lists: Vec<Vec<u64>> = (0..50).map(|list| items(list).collect()).collect();
            let hashed: Vec<List> = lists.iter().map(|list| List::new(list.len(), |at| hash(list[at]))).collect();
            let groups = Groups::new(par, hashed.iter().collect()).unwrap();
            let values = groups.values(par);
            let mut seen = HashMap::new();
            for (at, list) in lists.iter().enumerate() {
                assert_eq!(groups.of(at, 0).count(), list.len());
                for (item, (group, first)) in list.iter().zip(groups.of(at, 0)) {
                    assert_eq!(first, !seen.contains_key(item));
                    if first {
                        values.set(group, *item as u32 + 1);
                    }
                    assert_eq!(*seen.entry(item).or_insert(group), group);
                    assert_eq!(values.get(group), *item as u32 + 1);
                }
                for from in [0, list.len() / 3, list.len()] {
                    assert!(groups.of(at, from).eq(groups.of(at, 0).skip(from)));
                }
            }
        });
    }

    #[test]
    fn a_table_numbers_groups_in_order() {
        let mut table = Table::new();
        // Many share a low half, and so their first slot.
        let hash = |at: u32| (u128::from(at) << 64) | u128::from(at / 8) << 4;
        for at in 0..100_000 {
            assert_eq!(table.enter(hash(at)), (at, true));
        }
        assert!((0..100_000).all(|at| table.enter(hash(at)) == (at, false)));
    }
}
