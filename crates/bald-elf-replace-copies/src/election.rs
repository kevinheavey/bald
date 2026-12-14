use super::{Candidate, LinkOrder, ObjectIndex, Symbol};
use bald_elf_types::{STB_GLOBAL, STB_WEAK};

// One spelling, one real ELF symbol per object. Model the maps with
// one slot, checking that all accesses are to that spelling.
pub struct Object<'a> {
    name: &'a [u8],
    symbols: [Symbol; 1],
}

impl<'a> Object<'a> {
    fn symbol_name(&self, i: usize) -> &'a [u8] {
        assert!(i == 0);
        self.name
    }
}

pub struct FxHashSet<K>(Option<K>);
impl FxHashSet<&[u8]> {
    fn contains(&self, key: &[u8]) -> bool {
        self.0 == Some(key)
    }
}

pub struct FxHashMap<K, V>(K, Option<V>);
impl<V> Default for FxHashMap<&[u8], V> {
    fn default() -> Self {
        Self(b"x", None)
    }
}

struct Entry<'a, V>(&'a mut Option<V>);
impl<'a, V> Entry<'a, V> {
    fn or_insert(self, initial: V) -> &'a mut V {
        self.0.get_or_insert(initial)
    }
}

impl<'a, V> FxHashMap<&'a [u8], V> {
    fn get(&self, key: &[u8]) -> Option<&V> {
        assert!(key == self.0);
        self.1.as_ref()
    }

    fn entry(&mut self, key: &[u8]) -> Entry<'_, V> {
        assert!(key == self.0);
        Entry(&mut self.1)
    }

    fn into_iter(self) -> impl Iterator<Item = (&'a [u8], V)> {
        self.1.map(|v| (self.0, v)).into_iter()
    }

    fn extend(&mut self, values: impl Iterator<Item = (&'a [u8], V)>) {
        for (key, value) in values {
            *self.entry(key).0 = Some(value);
        }
    }
}

include!("elect.rs");

#[kani::proof]
#[kani::unwind(4)]
fn owner_follows_selected_definitions_in_link_order() {
    let x = b"x".as_slice();
    let selected: [bool; 3] = kani::any();
    let strong: u8 = kani::any();
    kani::assume(strong <= 3); // 3 means all weak, no duplicate strong definitions.
    let rank: [usize; 3] = kani::any();
    kani::assume(rank[0] != rank[1] && rank[1] != rank[2] && rank[0] != rank[2]);
    let known: [bool; 3] = kani::any();
    let incumbent = kani::any::<bool>().then(|| usize::from(kani::any::<u8>() % 3));
    let mut owner = FxHashMap(x, incumbent.map(ObjectIndex));
    let objects = [0, 1, 2].map(|i| {
        let binding = if i == strong { STB_GLOBAL } else { STB_WEAK };
        Object { name: x, symbols: [Symbol { name: 0, info: binding << 4, other: 0, shndx: 1, value: 0, size: 1 }] }
    });
    let defines = selected.map(|present| FxHashSet(present.then_some(x)));
    let result = elect(objects.iter(), &defines, &mut owner, &|i| known[i.0].then_some(LinkOrder(rank[i.0])));
    let winner = owner.get(x).map(|i| i.0);
    let pinned = incumbent.is_some_and(|i| selected[i]);
    // Order matters exactly when two or more selected weak candidates
    // precede the first selected strong one. A live incumbent skips election.
    let stop = (0..3).find(|&i| selected[i] && i == usize::from(strong)).unwrap_or(3);
    let prefix = |i: usize| i < stop && selected[i];
    let ambiguous = (0..3).filter(|&i| prefix(i)).count() > 1 && (0..3).any(|i| prefix(i) && !known[i]);
    assert!(result.is_err() == (!pinned && ambiguous));
    if result.is_err() {
        assert!(winner == incumbent);
        return;
    }
    if pinned || !selected.iter().any(|&s| s) {
        assert!(winner == incumbent);
    } else {
        let best = (0..3).filter(|&i| selected[i]).min_by_key(|&i| (u8::from(i != usize::from(strong)), rank[i]));
        assert!(winner == best);
    }
    kani::cover!(pinned && incumbent == Some(0) && strong == 2 && selected[2], "live incumbent defers promotion");
    kani::cover!(
        incumbent == Some(0) && !selected[0] && winner == Some(2) && strong == 2 && selected[1],
        "strong replaces stale owner"
    );
    kani::cover!(
        incumbent.is_none() && strong == 3 && selected == [true; 3] && winner == Some(2),
        "third weak is first in link order"
    );
    kani::cover!(incumbent.is_none() && !selected[0] && strong == 0 && winner == Some(1), "unselected strong ignored");
}
