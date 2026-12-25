//! A map from names to values, by name index.
use super::NameId;
use rayon::prelude::*;

/// Values of a link's names. IDs are dense, so a lookup reads one entry, where
/// a hash table reads its control bytes too, and threads can fill the map
/// each at its own names. It suits values that many of the names have.
#[derive(Clone)]
pub struct NameMap<T> {
    entries: Vec<Option<T>>,
    len: usize,
}

impl<T> Default for NameMap<T> {
    fn default() -> Self {
        Self { entries: Vec::new(), len: 0 }
    }
}

impl<T> NameMap<T> {
    /// The map of `entries`, one per name in the order of their IDs.
    pub fn from_entries(par: &bald_par::Par, entries: Vec<Option<T>>) -> Self
    where
        T: Sync,
    {
        let len = par.iter(&entries).with_min_len(1 << 14).filter(|entry| entry.is_some()).count();
        Self { entries, len }
    }

    #[inline]
    pub fn get(&self, name: &NameId) -> Option<&T> {
        self.entries.get(name.index())?.as_ref()
    }

    #[inline]
    pub fn contains_key(&self, name: &NameId) -> bool {
        self.get(name).is_some()
    }

    pub fn insert(&mut self, name: NameId, value: T) -> Option<T> {
        if name.index() >= self.entries.len() {
            self.entries.resize_with(name.index() + 1, || None);
        }
        let previous = self.entries[name.index()].replace(value);
        self.len += usize::from(previous.is_none());
        previous
    }

    pub fn remove(&mut self, name: &NameId) -> Option<T> {
        let removed = self.entries.get_mut(name.index())?.take();
        self.len -= usize::from(removed.is_some());
        removed
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The names that have a value, in the order of their IDs.
    pub fn iter(&self) -> impl Iterator<Item = (NameId, &T)> {
        (self.entries.iter().enumerate())
            .filter_map(|(index, entry)| Some((NameId::from_usize_unchecked(index), entry.as_ref()?)))
    }

    pub fn keys(&self) -> impl Iterator<Item = NameId> {
        self.iter().map(|(name, _)| name)
    }
}

impl<T> std::ops::Index<&NameId> for NameMap<T> {
    type Output = T;

    #[inline]
    fn index(&self, name: &NameId) -> &T {
        self.get(name).expect("the name has a value")
    }
}

impl<T> Extend<(NameId, T)> for NameMap<T> {
    fn extend<I: IntoIterator<Item = (NameId, T)>>(&mut self, items: I) {
        for (name, value) in items {
            self.insert(name, value);
        }
    }
}

impl<T> FromIterator<(NameId, T)> for NameMap<T> {
    fn from_iter<I: IntoIterator<Item = (NameId, T)>>(items: I) -> Self {
        let mut map = Self::default();
        map.extend(items);
        map
    }
}

#[test]
fn the_map_counts_replacements_and_removals() {
    let name = NameId::from_usize_unchecked;
    let mut map: NameMap<u32> = [(name(5), 50), (name(2), 20)].into_iter().collect();
    assert_eq!((map.len(), map.get(&name(5)), map.get(&name(3)), map.get(&name(9))), (2, Some(&50), None, None));
    assert_eq!(map.insert(name(5), 51), Some(50));
    assert_eq!(map.insert(name(9), 90), None);
    assert_eq!(map.iter().map(|(name, &value)| (name.index(), value)).collect::<Vec<_>>(), [(2, 20), (5, 51), (9, 90)]);
    assert_eq!((map.remove(&name(2)), map.remove(&name(2)), map.remove(&name(99))), (Some(20), None, None));
    assert_eq!((map.len(), map.is_empty(), map.contains_key(&name(2))), (2, false, false));
    let entries = vec![None, Some(1), None, Some(3)];
    let map = bald_test_support_par::par(|par| NameMap::from_entries(par, entries));
    assert_eq!((map.len(), map.keys().map(NameId::index).collect::<Vec<_>>()), (2, vec![1, 3]));
}
