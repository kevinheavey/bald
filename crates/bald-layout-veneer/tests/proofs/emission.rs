// Exercise the same redirect and veneer emission as finalize, stopping
// before the redirects are stored in the sharded lookup backend.
use super::RANGE;
use crate::{GroupRoutes, Islands, OutputSection, RoutedGroup, Veneer, in_range};
include!("../../src/group.rs");

pub(super) fn verify(
    sections: &[OutputSection],
    islands: &Islands,
    group: &RoutedGroup,
    policy: bald_elf_ppc64::ThunkPolicy,
    site: u64,
    gap: u64,
    slot: u64,
    indirect: bool,
) -> Vec<Veneer> {
    let pads = FxHashMap(Vec::new());
    let result = group_routes(&bald_par::Par, sections, &[], islands, group, RANGE as i64, &pads, policy);
    assert!(result.is_ok());
    let Ok((redirects, veneers)) = result else { unreachable!() };
    assert!(redirects.len() == 1 + usize::from(indirect));
    assert!(redirects[0] == (site, slot));
    if indirect {
        assert!(redirects[1] == (site + gap, slot + 16));
    }
    veneers
}

// A single ordered part, with at most two distinct targets. Replace
// Rayon scheduling and the hash table, retaining the production lookups.
mod bald_par {
    pub struct Par;
    impl Par {
        pub fn iter<'a, T>(&self, items: &'a [T]) -> std::slice::Iter<'a, T> {
            items.iter()
        }
    }
}
struct OnePart<B>(B);
impl<B> OnePart<B> {
    fn flatten(self) -> B {
        self.0
    }
}
trait Sequential: Iterator + Sized {
    fn map_par<B>(mut self, f: impl FnOnce(&bald_par::Par, Self::Item) -> B) -> OnePart<B> {
        let part = self.next().unwrap();
        assert!(self.next().is_none());
        OnePart(f(&bald_par::Par, part))
    }
    fn find_first(mut self, f: impl FnMut(&Self::Item) -> bool) -> Option<Self::Item> {
        self.find(f)
    }
}
impl<I: Iterator> Sequential for I {}

struct FxHashMap<K, V>(Vec<(K, V)>);
impl FromIterator<(u64, u64)> for FxHashMap<u64, u64> {
    fn from_iter<T: IntoIterator<Item = (u64, u64)>>(iter: T) -> Self {
        let mut entries = Self(Vec::with_capacity(2));
        for (key, value) in iter {
            assert!(entries.get(&key).is_none());
            entries.0.push((key, value));
        }
        entries
    }
}
impl FxHashMap<u64, u64> {
    fn get(&self, key: &u64) -> Option<&u64> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, value)| value)
    }
}
impl std::ops::Index<&u64> for FxHashMap<u64, u64> {
    type Output = u64;
    fn index(&self, key: &u64) -> &u64 {
        self.get(key).unwrap()
    }
}
impl IntoIterator for FxHashMap<u64, u64> {
    type Item = (u64, u64);
    type IntoIter = std::vec::IntoIter<Self::Item>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

// No error is valid for a settled batch. Fail immediately instead of
// constructing and destroying diagnostics.
#[allow(dead_code, reason = "Kani substitution")]
pub(super) fn internal(_: impl Into<String>) -> anyhow::Error {
    panic!("unexpected rejection of settled group")
}
#[allow(dead_code, reason = "Kani substitution")]
pub(super) fn drop_error(_: &mut anyhow::Error) {
    panic!("unexpected group error")
}

#[allow(dead_code, reason = "Kani substitution")]
pub(super) struct Pair<T>(std::marker::PhantomData<T>);
#[allow(dead_code, reason = "Kani substitution")]
impl<T> Pair<T> {
    pub(super) fn sort<K: Ord, F: FnMut(&T) -> K>(entries: &mut [T], mut key: F) {
        assert!(entries.len() <= 2);
        if entries.len() == 2 && key(&entries[1]) < key(&entries[0]) {
            entries.swap(0, 1);
        }
    }
}

#[allow(dead_code, reason = "Kani substitution")]
pub(super) fn unexpected_format(_: std::fmt::Arguments<'_>) -> String {
    panic!("unexpected diagnostic")
}
