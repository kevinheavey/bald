//! Validated name maps use direct indices when their encoded entries are dense.
use bald_ragged_table::RaggedTable;
use hashbrown::HashMap;

const DENSE_MIN: usize = 4096;

type Key = (u8, u32);
type NameMap<'a> = HashMap<Key, &'a str>;

/// Collects encoded names and exposes their keys for index validation.
/// Consume the builder with [`Self::finish`] to obtain a lookup table.
///
/// ```
/// use bald_wasm_binary::debug_names::DebugNamesBuilder;
/// let mut names = DebugNamesBuilder::default();
/// names.insert((1, 0), "entry");
/// let names = names.finish();
/// assert_eq!(names.get(&(1, 0)), Some(&"entry"));
/// ```
///
/// ```compile_fail
/// use bald_wasm_binary::debug_names::DebugNamesBuilder;
/// let names = DebugNamesBuilder::default();
/// names.get(&(1, 0));
/// ```
pub struct DebugNamesBuilder<'a>(Pending<'a>);

enum Pending<'a> {
    Sparse(NameMap<'a>),
    Ordered(Vec<(Key, &'a str)>),
}

impl Default for DebugNamesBuilder<'_> {
    #[inline]
    fn default() -> Self {
        Self(Pending::Sparse(HashMap::new()))
    }
}

impl<'a> DebugNamesBuilder<'a> {
    // Capacity comes from the encoded count bounded by available input bytes.
    // Large, increasing name lists can be checked without hashing each entry.
    pub fn reserve(&mut self, additional: usize) {
        if matches!(&self.0, Pending::Sparse(map) if map.is_empty()) && additional >= DENSE_MIN {
            self.0 = Pending::Ordered(Vec::with_capacity(additional));
            return;
        }
        match &mut self.0 {
            Pending::Sparse(map) => map.reserve(additional),
            Pending::Ordered(entries) => entries.reserve(additional),
        }
    }

    #[inline]
    pub fn insert(&mut self, key: Key, name: &'a str) -> Option<&'a str> {
        match &mut self.0 {
            Pending::Sparse(map) => map.insert(key, name),
            Pending::Ordered(entries) if entries.last().is_none_or(|&(last, _)| last < key) => {
                entries.push((key, name));
                None
            }
            Pending::Ordered(entries) => {
                // Arbitrary order is valid. Preserve duplicate detection across the ordered prefix.
                let mut map = Self::hash_entries::<1>(std::mem::take(entries));
                let previous = map.insert(key, name);
                self.0 = Pending::Sparse(map);
                previous
            }
        }
    }

    fn hash_entries<const ADDITIONAL: usize>(entries: Vec<(Key, &'a str)>) -> NameMap<'a> {
        let mut map = HashMap::with_capacity(entries.len() + ADDITIONAL);
        map.extend(entries);
        map
    }

    #[inline]
    pub fn keys(&self) -> impl Iterator<Item = &(u8, u32)> {
        let (map, entries) = match &self.0 {
            Pending::Sparse(map) => (Some(map), &[][..]),
            Pending::Ordered(entries) => (None, entries.as_slice()),
        };
        map.into_iter().flat_map(|map| map.keys()).chain(entries.iter().map(|(key, _)| key))
    }
    /// Choose the lookup representation for the collected names.
    #[must_use]
    #[inline]
    pub fn finish(self) -> DebugNames<'a> {
        let count = match &self.0 {
            Pending::Sparse(map) => map.len(),
            Pending::Ordered(entries) => entries.len(),
        };
        if count < DENSE_MIN { self.into_sparse() } else { self.finish_large(count) }
    }

    fn into_sparse(self) -> DebugNames<'a> {
        let map = match self.0 {
            Pending::Sparse(map) => map,
            Pending::Ordered(entries) => Self::hash_entries::<0>(entries),
        };
        DebugNames(Lookup::Sparse(map))
    }

    fn dense_lengths(&self, count: usize) -> Option<[usize; 10]> {
        let mut lengths = [0usize; 10];
        for &(kind, index) in self.keys() {
            let length = lengths.get_mut(kind as usize)?;
            *length = (*length).max((index as usize).checked_add(1)?);
        }
        // A sparse or adversarial index must never price an unbounded table.
        let slots = lengths.iter().try_fold(0usize, |sum, n| sum.checked_add(*n))?;
        (slots <= count.saturating_mul(2)).then_some(lengths)
    }
    fn finish_large(self, count: usize) -> DebugNames<'a> {
        let Some(lengths) = self.dense_lengths(count) else {
            return self.into_sparse();
        };
        let mut table = RaggedTable::filled(lengths, None);
        match self.0 {
            Pending::Sparse(map) => {
                for ((kind, index), name) in map {
                    table[kind as usize][index as usize] = Some(name);
                }
            }
            Pending::Ordered(entries) => {
                for ((kind, index), name) in entries {
                    table[kind as usize][index as usize] = Some(name);
                }
            }
        }
        DebugNames(Lookup::Dense(table))
    }
}

/// A finished lookup table of names borrowed from the input.
///
/// ```compile_fail
/// use bald_wasm_binary::debug_names::DebugNamesBuilder;
/// let mut names = DebugNamesBuilder::default().finish();
/// names.insert((1, 0), "late");
/// ```
pub struct DebugNames<'a>(Lookup<'a>);

enum Lookup<'a> {
    Sparse(NameMap<'a>),
    Dense(RaggedTable<Option<&'a str>>),
}

impl Default for DebugNames<'_> {
    #[inline]
    fn default() -> Self {
        Self(Lookup::Sparse(HashMap::new()))
    }
}

impl<'a> DebugNames<'a> {
    #[inline]
    pub fn is_empty(&self) -> bool {
        // A dense table has at least 4096 entries.
        matches!(&self.0, Lookup::Sparse(map) if map.is_empty())
    }

    #[inline]
    pub fn get(&self, &(kind, index): &(u8, u32)) -> Option<&&'a str> {
        match &self.0 {
            Lookup::Sparse(map) => map.get(&(kind, index)),
            Lookup::Dense(table) => table.get(kind as usize)?.get(index as usize)?.as_ref(),
        }
    }
}

/// Visit the stored entries in unspecified order. The dense representation
/// has at most two slots per name, independent of unnamed input sections.
#[inline]
pub fn visit<'a>(names: &DebugNames<'a>, mut visit: impl FnMut((u8, u32), &'a str)) {
    match &names.0 {
        Lookup::Sparse(map) => {
            for (&key, &name) in map {
                visit(key, name);
            }
        }
        Lookup::Dense(table) => {
            for (kind, row) in table.iter().enumerate() {
                for (index, &entry) in row.iter().enumerate() {
                    if let Some(name) = entry {
                        visit((kind as u8, index as u32), name);
                    }
                }
            }
        }
    }
}

impl<'a> std::ops::Index<&(u8, u32)> for DebugNames<'a> {
    type Output = &'a str;
    fn index(&self, key: &(u8, u32)) -> &&'a str {
        self.get(key).expect("missing debug name")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check_visit(map: &DebugNames<'_>, count: usize) {
        let mut collected = NameMap::default();
        visit(map, |key, name| {
            assert_eq!(map.get(&key), Some(&name));
            assert!(collected.insert(key, name).is_none());
        });
        assert_eq!(collected.len(), count);
    }
    #[test]
    fn dense_names_preserve_holes_kinds_and_borrowed_bytes() {
        let names: Vec<_> = (0..5000).map(|n| format!("name-{n}-☃")).collect();
        let mut map = DebugNamesBuilder::default();
        map.reserve(5000);
        for (index, name) in names.iter().enumerate() {
            assert!(map.insert((1, index as u32 * 2), name).is_none());
        }
        assert_eq!(map.insert((7, 0), "global"), None);
        assert!(matches!(map.0, Pending::Ordered(_)));
        let map = map.finish();
        assert!(matches!(map.0, Lookup::Dense(_)));
        check_visit(&map, 5001);
        for (index, name) in names.iter().enumerate() {
            let actual = map.get(&(1, index as u32 * 2)).unwrap();
            assert_eq!(*actual, name);
            assert_eq!(actual.as_ptr(), name.as_ptr());
            assert!(map.get(&(1, index as u32 * 2 + 1)).is_none());
        }
        assert_eq!(map.get(&(7, 0)), Some(&"global"));
        assert!(map.get(&(255, u32::MAX)).is_none());
    }
    #[test]
    fn sparse_names_do_not_allocate_from_large_indices() {
        let mut map = DebugNamesBuilder::default();
        for index in 0..5000 {
            map.insert((1, index), "function");
        }
        map.insert((9, u32::MAX), "sparse");
        let map = map.finish();
        assert!(matches!(map.0, Lookup::Sparse(_)));
        check_visit(&map, 5001);
        assert_eq!(map.get(&(9, u32::MAX)), Some(&"sparse"));
        let mut tiny = DebugNamesBuilder::default();
        tiny.insert((1, 0), "tiny");
        let tiny = tiny.finish();
        assert!(matches!(tiny.0, Lookup::Sparse(_)));
    }
    #[test]
    fn unordered_names_fall_back_and_find_duplicates_in_the_prefix() {
        for key in [(1, 0), (1, 2499), (1, 4999)] {
            let mut map = DebugNamesBuilder::default();
            map.reserve(5000);
            for index in 0..5000 {
                assert_eq!(map.insert((1, index), "old"), None);
            }
            assert_eq!(map.insert(key, "replacement"), Some("old"));
            assert!(matches!(map.0, Pending::Sparse(_)));
            let map = map.finish();
            assert_eq!(map.get(&key), Some(&"replacement"));
        }
        let mut map = DebugNamesBuilder::default();
        map.reserve(5000);
        for index in 0..5000 {
            map.insert((9, index), "data");
        }
        assert_eq!(map.insert((1, 0), "function"), None);
        let map = map.finish();
        assert_eq!(map.get(&(9, 4999)), Some(&"data"));
        assert_eq!(map.get(&(1, 0)), Some(&"function"));
    }
    #[test]
    fn ordered_sparse_and_short_lists_finalize_without_dense_allocation() {
        let mut map = DebugNamesBuilder::default();
        map.reserve(5000);
        for index in 0..5000 {
            map.insert((1, index), "function");
        }
        map.insert((9, u32::MAX), "sparse");
        let map = map.finish();
        assert!(matches!(map.0, Lookup::Sparse(_)));
        assert_eq!(map.get(&(9, u32::MAX)), Some(&"sparse"));
        let mut short = DebugNamesBuilder::default();
        short.reserve(5000);
        short.insert((1, 0), "one");
        let short = short.finish();
        assert!(matches!(short.0, Lookup::Sparse(_)));
        assert_eq!(short.get(&(1, 0)), Some(&"one"));
    }
}
