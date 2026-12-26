//! Maps and sets keyed by `NameId`. A link interns its names densely from
//! zero, so finding one takes an array access where a hash table would hash
//! the ID and compare a group of tags: several passes look a name up for
//! every relocation.

use bald_macho_names::NameId;
use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

/// A map from names, iterated in insertion order until a name is removed.
#[derive(Clone, Debug)]
pub struct NameMap<V> {
    /// Per name, one more than the index of its entry, or zero.
    slots: Vec<u32>,
    entries: Vec<(NameId, V)>,
}

impl<V> Default for NameMap<V> {
    fn default() -> Self {
        Self { slots: Vec::new(), entries: Vec::new() }
    }
}

impl<V> NameMap<V> {
    pub fn with_capacity(entries: usize) -> Self {
        Self { slots: Vec::new(), entries: Vec::with_capacity(entries) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// One more than the greatest name that was ever in the map, or more.
    #[inline]
    pub fn span(&self) -> usize {
        self.slots.len()
    }

    #[inline]
    fn find(&self, name: NameId) -> Option<usize> {
        match self.slots.get(name.index()) {
            None | Some(0) => None,
            Some(&slot) => Some(slot as usize - 1),
        }
    }

    #[inline]
    pub fn contains_key(&self, name: &NameId) -> bool {
        self.slots.get(name.index()).is_some_and(|&slot| slot != 0)
    }

    #[inline]
    pub fn get(&self, name: &NameId) -> Option<&V> {
        Some(&self.entries[self.find(*name)?].1)
    }

    #[inline]
    pub fn get_mut(&mut self, name: &NameId) -> Option<&mut V> {
        let index = self.find(*name)?;
        Some(&mut self.entries[index].1)
    }

    /// The map of `entries`, which are all among the first `names` names and
    /// name none of them twice.
    pub fn from_distinct(par: &bald_par::Par, names: usize, entries: Vec<(NameId, V)>) -> Self
    where
        V: Sync,
    {
        use rayon::iter::{IndexedParallelIterator as _, ParallelIterator as _};
        let slots: Vec<AtomicU32> = par.into_iter(0..names).with_min_len(1 << 14).map(|_| AtomicU32::new(0)).collect();
        // A `NameId` is a u32 and each has one entry at most.
        par.iter(&entries).with_min_len(1 << 12).enumerate().for_each(|(index, (name, _))| {
            let slot = slots[name.index()].swap(index as u32 + 1, Relaxed);
            assert_eq!(slot, 0, "a name comes twice");
        });
        Self { slots: slots.into_iter().map(AtomicU32::into_inner).collect(), entries }
    }

    pub fn insert(&mut self, name: NameId, value: V) -> Option<V> {
        match self.entry(name) {
            Entry::Occupied(mut entry) => Some(entry.insert(value)),
            Entry::Vacant(entry) => {
                entry.insert(value);
                None
            }
        }
    }

    pub fn remove(&mut self, name: &NameId) -> Option<V> {
        let index = self.find(*name)?;
        self.slots[name.index()] = 0;
        let (_, value) = self.entries.swap_remove(index);
        if let Some((moved, _)) = self.entries.get(index) {
            self.slots[moved.index()] = index as u32 + 1;
        }
        Some(value)
    }

    #[inline]
    pub fn entry(&mut self, name: NameId) -> Entry<'_, V> {
        match self.find(name) {
            Some(index) => Entry::Occupied(OccupiedEntry { map: self, index }),
            None => Entry::Vacant(VacantEntry { map: self, name }),
        }
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&NameId, &mut V) -> bool) {
        let Self { slots, entries } = self;
        let mut kept = 0;
        entries.retain_mut(|(name, value)| {
            let keep = keep(name, value);
            kept += u32::from(keep);
            slots[name.index()] = if keep { kept } else { 0 };
            keep
        });
    }

    #[inline]
    pub fn iter(&self) -> Iter<'_, V> {
        self.entries.iter().map(|(name, value)| (name, value))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (&NameId, &mut V)> {
        self.entries.iter_mut().map(|(name, value)| (&*name, value))
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = &NameId> + Clone {
        self.entries.iter().map(|(name, _)| name)
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + Clone {
        self.entries.iter().map(|(_, value)| value)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.entries.iter_mut().map(|(_, value)| value)
    }

    pub fn into_values(self) -> impl Iterator<Item = V> {
        self.entries.into_iter().map(|(_, value)| value)
    }

    /// The entries in iteration order, for a parallel walk.
    pub fn as_slice(&self) -> &[(NameId, V)] {
        &self.entries
    }
}

pub type Iter<'a, V> = std::iter::Map<std::slice::Iter<'a, (NameId, V)>, fn(&'a (NameId, V)) -> (&'a NameId, &'a V)>;

impl<'a, V> IntoIterator for &'a NameMap<V> {
    type Item = (&'a NameId, &'a V);
    type IntoIter = Iter<'a, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<V> IntoIterator for NameMap<V> {
    type Item = (NameId, V);
    type IntoIter = std::vec::IntoIter<(NameId, V)>;
    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<V> Extend<(NameId, V)> for NameMap<V> {
    fn extend<I: IntoIterator<Item = (NameId, V)>>(&mut self, entries: I) {
        for (name, value) in entries {
            self.insert(name, value);
        }
    }
}

impl<V> FromIterator<(NameId, V)> for NameMap<V> {
    fn from_iter<I: IntoIterator<Item = (NameId, V)>>(entries: I) -> Self {
        let mut map = Self::default();
        map.extend(entries);
        map
    }
}

impl<V: Send> rayon::iter::FromParallelIterator<(NameId, V)> for NameMap<V> {
    #[expect(clippy::disallowed_methods, reason = "the caller's Par made the iterator")]
    fn from_par_iter<I: rayon::iter::IntoParallelIterator<Item = (NameId, V)>>(entries: I) -> Self {
        use rayon::iter::ParallelIterator as _;
        entries.into_par_iter().collect::<Vec<_>>().into_iter().collect()
    }
}

impl<V, const N: usize> From<[(NameId, V); N]> for NameMap<V> {
    fn from(entries: [(NameId, V); N]) -> Self {
        entries.into_iter().collect()
    }
}

impl<V> std::ops::Index<&NameId> for NameMap<V> {
    type Output = V;
    #[inline]
    fn index(&self, name: &NameId) -> &V {
        self.get(name).expect("a name in the map")
    }
}

impl<V: PartialEq> PartialEq for NameMap<V> {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().all(|(name, value)| other.get(name) == Some(value))
    }
}

impl<V: Eq> Eq for NameMap<V> {}

pub enum Entry<'a, V> {
    Occupied(OccupiedEntry<'a, V>),
    Vacant(VacantEntry<'a, V>),
}

impl<'a, V> Entry<'a, V> {
    #[inline]
    pub fn or_insert_with(self, value: impl FnOnce() -> V) -> &'a mut V {
        match self {
            Self::Occupied(entry) => entry.into_mut(),
            Self::Vacant(entry) => entry.insert(value()),
        }
    }

    #[inline]
    pub fn or_insert(self, value: V) -> &'a mut V {
        self.or_insert_with(|| value)
    }

    #[inline]
    pub fn or_default(self) -> &'a mut V
    where
        V: Default,
    {
        self.or_insert_with(V::default)
    }

    #[must_use]
    pub fn and_modify(mut self, change: impl FnOnce(&mut V)) -> Self {
        if let Self::Occupied(entry) = &mut self {
            change(entry.get_mut());
        }
        self
    }
}

pub struct OccupiedEntry<'a, V> {
    map: &'a mut NameMap<V>,
    index: usize,
}

impl<'a, V> OccupiedEntry<'a, V> {
    #[inline]
    pub fn get(&self) -> &V {
        &self.map.entries[self.index].1
    }

    #[inline]
    pub fn get_mut(&mut self) -> &mut V {
        &mut self.map.entries[self.index].1
    }

    #[inline]
    pub fn into_mut(self) -> &'a mut V {
        &mut self.map.entries[self.index].1
    }

    pub fn insert(&mut self, value: V) -> V {
        std::mem::replace(self.get_mut(), value)
    }
}

pub struct VacantEntry<'a, V> {
    map: &'a mut NameMap<V>,
    name: NameId,
}

impl<'a, V> VacantEntry<'a, V> {
    pub fn insert(self, value: V) -> &'a mut V {
        let NameMap { slots, entries } = self.map;
        let at = self.name.index();
        if at >= slots.len() {
            slots.resize((at + 1).next_power_of_two(), 0);
        }
        entries.push((self.name, value));
        // A `NameId` is a u32 and each has one entry at most.
        slots[at] = entries.len() as u32;
        &mut entries.last_mut().expect("the entry just pushed").1
    }
}

/// A set of names, iterated in the order the names were interned.
#[derive(Clone, Debug, Default)]
pub struct NameSet {
    words: Vec<u64>,
    len: usize,
}

impl NameSet {
    /// The names whose bits are set, 64 to a word.
    pub fn from_words(words: Vec<u64>) -> Self {
        let len = words.iter().map(|word| word.count_ones() as usize).sum();
        Self { words, len }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    pub fn contains(&self, name: &NameId) -> bool {
        let at = name.index();
        self.words.get(at / 64).is_some_and(|word| word >> (at % 64) & 1 != 0)
    }

    /// Add `name`, and say whether it was missing.
    #[inline]
    pub fn insert(&mut self, name: NameId) -> bool {
        let (word, bit) = (name.index() / 64, 1 << (name.index() % 64));
        if word >= self.words.len() {
            self.words.resize((word + 1).next_power_of_two(), 0);
        }
        let new = self.words[word] & bit == 0;
        self.words[word] |= bit;
        self.len += usize::from(new);
        new
    }

    /// Take `name` out, and say whether it was there.
    pub fn remove(&mut self, name: &NameId) -> bool {
        let there = self.contains(name);
        if there {
            self.words[name.index() / 64] &= !(1 << (name.index() % 64));
            self.len -= 1;
        }
        there
    }

    pub fn iter(&self) -> SetIter<'_> {
        SetIter { words: &self.words, at: 0, left: self.words.first().copied().unwrap_or(0) }
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&NameId) -> bool) {
        for at in 0..self.words.len() {
            let mut left = self.words[at];
            while left != 0 {
                let bit = left.isolate_lowest_one();
                left ^= bit;
                if !keep(&NameId::from_usize_unchecked(at * 64 + bit.trailing_zeros() as usize)) {
                    self.words[at] ^= bit;
                    self.len -= 1;
                }
            }
        }
    }
}

#[derive(Clone)]
pub struct SetIter<'a> {
    words: &'a [u64],
    at: usize,
    left: u64,
}

impl Iterator for SetIter<'_> {
    type Item = NameId;

    #[inline]
    fn next(&mut self) -> Option<NameId> {
        while self.left == 0 {
            self.at += 1;
            self.left = *self.words.get(self.at)?;
        }
        let bit = self.left.trailing_zeros() as usize;
        self.left &= self.left - 1;
        Some(NameId::from_usize_unchecked(self.at * 64 + bit))
    }
}

impl<'a> IntoIterator for &'a NameSet {
    type Item = NameId;
    type IntoIter = SetIter<'a>;
    fn into_iter(self) -> SetIter<'a> {
        self.iter()
    }
}

impl Extend<NameId> for NameSet {
    fn extend<I: IntoIterator<Item = NameId>>(&mut self, names: I) {
        for name in names {
            self.insert(name);
        }
    }
}

impl<'a> Extend<&'a NameId> for NameSet {
    fn extend<I: IntoIterator<Item = &'a NameId>>(&mut self, names: I) {
        self.extend(names.into_iter().copied());
    }
}

impl FromIterator<NameId> for NameSet {
    fn from_iter<I: IntoIterator<Item = NameId>>(names: I) -> Self {
        let mut set = Self::default();
        set.extend(names);
        set
    }
}

impl rayon::iter::FromParallelIterator<NameId> for NameSet {
    #[expect(clippy::disallowed_methods, reason = "the caller's Par made the iterator")]
    fn from_par_iter<I: rayon::iter::IntoParallelIterator<Item = NameId>>(names: I) -> Self {
        use rayon::iter::ParallelIterator as _;
        names.into_par_iter().collect::<Vec<_>>().into_iter().collect()
    }
}

impl<const N: usize> From<[NameId; N]> for NameSet {
    fn from(names: [NameId; N]) -> Self {
        names.into_iter().collect()
    }
}

impl PartialEq for NameSet {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl Eq for NameSet {}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    fn id(index: usize) -> NameId {
        NameId::from_usize_unchecked(index)
    }

    /// The same changes as a `BTreeMap` and `BTreeSet`, in a fixed random order.
    #[test]
    fn match_ordered_collections() {
        let (mut map, mut set) = (NameMap::default(), NameSet::default());
        let (mut plain_map, mut plain_set) = (BTreeMap::new(), BTreeSet::new());
        let mut state = 1u64;
        for step in 0..20_000 {
            state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
            let name = id((state >> 33) as usize % 700);
            match state >> 60 {
                0..=5 => {
                    assert_eq!(map.remove(&name), plain_map.remove(&name));
                    assert_eq!(set.remove(&name), plain_set.remove(&name));
                }
                6..=9 => {
                    *map.entry(name).or_insert(0) += step;
                    *plain_map.entry(name).or_insert(0) += step;
                    assert_eq!(set.insert(name), plain_set.insert(name));
                }
                _ => {
                    assert_eq!(map.insert(name, step), plain_map.insert(name, step));
                    set.extend([name]);
                    plain_set.insert(name);
                }
            }
            if step % 1000 == 999 {
                map.retain(|name, value| name.index() % 7 != 0 && *value % 5 != 0);
                plain_map.retain(|name, value| name.index() % 7 != 0 && *value % 5 != 0);
                set.retain(|name| name.index() % 7 != 0);
                plain_set.retain(|name| name.index() % 7 != 0);
            }
            assert_eq!(map.get(&name), plain_map.get(&name));
            assert_eq!(set.contains(&name), plain_set.contains(&name));
            assert_eq!((map.len(), set.len()), (plain_map.len(), plain_set.len()));
        }
        assert_eq!(map.iter().collect::<BTreeMap<_, _>>(), plain_map.iter().collect());
        assert!(set.iter().eq(plain_set.iter().copied()));
        assert!(!map.contains_key(&id(1 << 20)) && !set.contains(&id(1 << 20)));
    }

    #[test]
    fn a_map_of_distinct_entries_finds_each() {
        let entries = vec![(id(9), 1), (id(2), 2), (id(5), 3)];
        let map = bald_test_support_par::par(|par| NameMap::from_distinct(par, 12, entries.clone()));
        assert_eq!(map.as_slice(), entries);
        assert!(entries.iter().all(|(name, value)| map.get(name) == Some(value)));
        assert!(!map.contains_key(&id(0)) && !map.contains_key(&id(40)));
    }

    #[test]
    fn entries_keep_insertion_order() {
        let map: NameMap<u8> = [(id(9), 1), (id(2), 2), (id(5), 3), (id(9), 4)].into();
        assert_eq!(map.as_slice(), [(id(9), 4), (id(2), 2), (id(5), 3)]);
        assert_eq!(map[&id(5)], 3);
        assert!(NameSet::default().iter().next().is_none());
    }
}
