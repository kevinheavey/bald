use super::{Entry, PARALLEL_ITEMS, SHARDS, shard};

// Four already-exact patterns. Keep the same split into parts, bucket
// construction and insertion order, with bounded storage and a linear
// dictionary for the single collision chain. No glob or token parsing.
struct Pattern(&'static str);
impl Pattern {
    fn exact_name(&self) -> Option<&[u8]> {
        Some(self.0.as_bytes())
    }
}
struct ExactIndex {
    shards: Vec<HashTable<Entry>>,
    longest: usize,
}
fn hash(_: &[u8]) -> u64 {
    0
}
fn fill_parallel<T: Send>(_: &mut [T], _: impl Fn(usize, &mut [T]) + Sync) {
    unreachable!("four patterns use one shard")
}

// One row per bucket, one bucket per part, four parts. Avoid making
// nested scratch storage 4*4*4 rows. Each write checks its actual bound.
trait Bounded: Copy + Default {
    type Storage: Copy + Default + AsRef<[Self]> + AsMut<[Self]>;
}
type Row = (u64, u32, u32);
impl Bounded for Row {
    type Storage = [Self; 1];
}
impl Bounded for Vec<Row> {
    type Storage = [Self; 1];
}
impl Bounded for (usize, Vec<Vec<Row>>) {
    type Storage = [Self; 4];
}
impl Bounded for HashTable<Entry> {
    type Storage = [Self; 1];
}
impl<T: Copy> Bounded for Option<T> {
    type Storage = [Self; 4];
}

#[derive(Clone, Copy, Default)]
struct Vec<T: Bounded> {
    data: T::Storage,
    len: usize,
}
impl<T: Bounded> Vec<T> {
    fn new() -> Self {
        Self::default()
    }
    fn with_capacity(cap: usize) -> Self {
        let out = Self::new();
        assert!(cap <= out.data.as_ref().len());
        out
    }
    fn push(&mut self, item: T) {
        self.data.as_mut()[self.len] = item;
        self.len += 1;
    }
}
impl<T: Bounded> std::ops::Deref for Vec<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.data.as_ref()[..self.len]
    }
}
impl<T: Bounded> std::ops::DerefMut for Vec<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.data.as_mut()[..self.len]
    }
}
impl<T: Bounded> FromIterator<T> for Vec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(items: I) -> Self {
        let mut result = Self::new();
        for item in items {
            result.push(item);
        }
        result
    }
}
impl<'a, T: Bounded> IntoIterator for &'a Vec<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[derive(Clone, Copy)]
struct HashTable<T: Copy>(Vec<Option<T>>);
impl<T: Copy> Default for HashTable<T> {
    fn default() -> Self {
        Self::new()
    }
}
impl<T: Copy> HashTable<T> {
    fn new() -> Self {
        Self(Vec::new())
    }
    fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }
    fn insert_unique(&mut self, key: u64, item: T, _: impl Fn(&T) -> u64) {
        assert!(key == 0);
        self.0.push(Some(item));
    }
    fn find(&self, key: u64, eq: impl Fn(&T) -> bool) -> Option<&T> {
        assert!(key == 0);
        for slot in &self.0 {
            let item = slot.as_ref().unwrap();
            if eq(item) {
                return Some(item);
            }
        }
        None
    }
}

include!("index.rs");

// Both nodes own a distinct spelling and compete for another. Swap their
// priority independently of numeric IDs. The duplicate occupies opposite slots.
#[kani::proof]
#[kani::unwind(5)]
fn exact_collisions_obey_list_precedence() {
    let swapped: bool = kani::any();
    let first = u32::from(swapped);
    let nodes = [[Pattern("a"), Pattern("aa")], [Pattern("aa"), Pattern("b")]];
    let order = [(first, &nodes[0][..]), (1 - first, &nodes[1][..])];
    let spelling = |entry: &Entry| {
        let list = usize::from(entry.node != first);
        nodes[list][entry.pattern as usize].exact_name().unwrap()
    };
    let index = ExactIndex::build(&order, spelling);
    assert!(index.longest == 2 && index.shards[0].0.len == 3);
    // A serial scan finds both "a" and "aa" at the first node,
    // even though the second node also begins with "aa".
    let (query, expected): (&[u8], Option<usize>) = match kani::any::<u8>() {
        0 => (b"a", Some(first as usize)),
        1 => (b"b", Some((1 - first) as usize)),
        2 => (b"aa", Some(first as usize)),
        3 => (b"ab", None),
        _ => (b"aaa", None),
    };
    let found = index.get(query, |entry| {
        assert!(query.len() <= 2);
        spelling(entry)
    });
    assert!(found == expected);
    kani::cover!(swapped && query == b"aa" && found == Some(1), "higher node wins when listed first");
    kani::cover!(!swapped && query == b"aa" && found == Some(0), "duplicate ignored");
    kani::cover!(query == b"ab" && found.is_none(), "absent collision");
    kani::cover!(query.len() > 2 && found.is_none(), "longest shortcut");
}
