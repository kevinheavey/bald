#[cfg(not(kani))]
use super::{LocalFunctions, find_local, record_local};

// Replace hashing and allocation only. There are at most two distinct
// keys. Always compare the actual key selected by production code.
#[cfg(kani)]
#[derive(Default)]
pub(super) struct HashMap<K, V>([Option<(K, V)>; 2]);
#[cfg(kani)]
struct Entry<'a, K, V>(&'a mut Option<(K, V)>, K);
#[cfg(kani)]
impl<K: Eq, V> HashMap<K, V> {
    fn get(&self, key: &K) -> Option<&V> {
        self.0.iter().flatten().find(|(k, _)| k == key).map(|(_, v)| v)
    }
    fn entry(&mut self, key: K) -> Entry<'_, K, V> {
        let slot = self.0.iter_mut().find(|slot| slot.as_ref().is_none_or(|(k, _)| *k == key)).expect("third unit");
        Entry(slot, key)
    }
}
#[cfg(kani)]
impl<K, V> Entry<'_, K, V> {
    fn and_modify(self, change: impl FnOnce(&mut V)) -> Self {
        if let Some((_, value)) = self.0 {
            change(value);
        }
        self
    }
    fn or_insert(self, value: V) {
        if self.0.is_none() {
            *self.0 = Some((self.1, value));
        }
    }
}
#[cfg(kani)]
include!("../../src/locals.rs");

fn check(a: u32, b: u32, reverse: bool, again: Option<u32>, last: u32) {
    let mut locals = LocalFunctions::default();
    let mut rows = [("a", a), ("b", b)];
    if reverse {
        rows.swap(0, 1);
    }
    for (unit, body) in rows {
        record_local(&mut locals, unit, "f", body);
    }
    assert!(find_local(&locals, "a", "f") == Some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
    assert!(find_local(&locals, "c", "f").is_none());
    assert!(find_local(&locals, "a", "g").is_none());
    if let Some(other) = again {
        record_local(&mut locals, "a", "f", other);
    }
    let ambiguous = again.is_some_and(|other| other != a);
    assert!(find_local(&locals, "a", "f") == (!ambiguous).then_some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
    // These prefixes reach every populated state for a key: one unique
    // body or conflicting bodies. A further record cannot undo ambiguity.
    record_local(&mut locals, "a", "f", last);
    let unique = !ambiguous && last == a;
    assert!(find_local(&locals, "a", "f") == unique.then_some(a));
    assert!(find_local(&locals, "b", "f") == Some(b));
}

#[cfg(all(test, not(kani)))]
#[test]
fn real_map_distinguishes_unit_and_local_ambiguity() {
    check(4, 8, false, Some(9), 4);
    check(8, 4, true, None, 8);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(5)]
fn distinct_units_reclaim_their_own_local_function() {
    let (a, b, reverse, again): (u32, u32, bool, Option<u32>) = kani::any();
    let last = kani::any();
    check(a, b, reverse, again, last);
    kani::cover!(a != b && reverse && again.is_none(), "distinct units, distinct bodies");
    kani::cover!(a == b && again == Some(a), "repeated identical definition");
    kani::cover!(last == a && a != b && again.is_some_and(|other| other != a), "ambiguity limited to one unit");
}
