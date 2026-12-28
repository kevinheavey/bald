//! Tables, trees, heaps and iterators that are kept, with keys that are views.
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

type Names<'a> = HashMap<(&'a str, &'a str), (&'a str, &'a str)>;

fn renamed<'a>(names: &Names<'a>, segment: &'a str, section: &'a str) -> (&'a str, &'a str) {
    names.get(&(segment, section)).copied().unwrap_or((segment, section))
}
fn number(ids: &mut HashMap<Box<[u8]>, u32>, name: &[u8]) -> u32 {
    if let Some(&id) = ids.get(name) {
        return id;
    }
    let id = ids.len() as u32;
    ids.insert(name.into(), id);
    id
}
fn smallest(costs: &[u64]) -> Vec<(u64, usize)> {
    let mut heap = BinaryHeap::new();
    for (i, &cost) in costs.iter().enumerate() {
        heap.push(Reverse((cost, i)));
    }
    let mut found = Vec::new();
    while let Some(Reverse(next)) = heap.pop() {
        found.push(next);
    }
    found
}
fn pairs(words: &[&str]) -> Vec<String> {
    let mut words = words.iter();
    let mut found = Vec::new();
    while let Some(word) = words.next() {
        let mut ahead = words.clone();
        match ahead.next() {
            Some(value) if word.starts_with('-') => {
                found.push(format!("{word}={value}"));
                words = ahead;
            }
            _ => found.push((*word).to_owned()),
        }
    }
    found
}

#[test]
fn table_of_views() {
    let mut names = Names::default();
    assert_eq!(renamed(&names, "a", "b"), ("a", "b"));
    assert_eq!(names.insert(("a", "b"), ("c", "d")), None);
    assert_eq!(names.insert(("a", "b"), ("e", "")), Some(("c", "d")));
    assert_eq!(renamed(&names, "a", "b"), ("e", ""));
    // The halves of a key are not joined.
    assert_eq!(renamed(&names, "ab", ""), ("ab", ""));
    assert_eq!(names.len(), 1);
}
#[test]
fn table_of_boxes() {
    let mut ids = HashMap::default();
    assert_eq!(number(&mut ids, b"x"), 0);
    assert_eq!(number(&mut ids, b""), 1);
    assert_eq!(number(&mut ids, b"\xff\0"), 2);
    assert_eq!(number(&mut ids, b""), 1);
    assert_eq!(ids.len(), 3);
}
#[test]
fn sets() {
    let set = HashSet::from([3, 1, 3]);
    assert_eq!((set.len(), set.contains(&1), set.contains(&2)), (2, true, false));
    let seen: HashSet<&[u8]> = [&b"a"[..], b"", b"a"].into_iter().collect();
    assert!(seen.len() == 2 && seen.contains(&b""[..]));
}
#[test]
fn trees_of_views() {
    let mut map: BTreeMap<&str, &str> = BTreeMap::from([("b", "1"), ("a", "2"), ("b", "3")]);
    // The last value of a key stays.
    assert_eq!(map.iter().map(|(k, v)| format!("{k}{v}")).collect::<Vec<_>>(), ["a2", "b3"]);
    assert_eq!(map.insert("a", "4"), Some("2"));
    assert_eq!(map.first_key_value(), Some((&"a", &"4")));
    let owned: BTreeMap<String, &str> = map.iter().map(|(k, v)| (k.to_uppercase(), *v)).collect();
    assert_eq!(owned.get("B"), Some(&"3"));
}
#[test]
fn ranges() {
    let map = BTreeMap::from([(1u64, 'a'), (3, 'b'), (5, 'c')]);
    let keys = |found: Vec<(&u64, &char)>| found.into_iter().map(|(k, _)| *k).collect::<Vec<_>>();
    assert_eq!(keys(map.range(3..).collect()), [3, 5]);
    assert_eq!(keys(map.range(..3).collect()), [1]);
    assert_eq!(keys(map.range(2..=5).collect()), [3, 5]);
    assert_eq!(keys(map.range(4..4).collect()), []);
    assert_eq!(map.range(..5).next_back(), Some((&3, &'b')));
}
#[test]
#[should_panic(expected = "range start is greater than range end in BTreeMap")]
fn range_backwards() {
    let (low, high) = (4, 3);
    let _ = BTreeMap::from([(1, 2)]).range(low..high).count();
}
#[test]
fn differences() {
    let (a, b) = (BTreeSet::from(["c", "a", "b"]), BTreeSet::from(["b", "d"]));
    assert_eq!(a.difference(&b).copied().collect::<Vec<_>>(), ["a", "c"]);
    assert_eq!(b.difference(&a).copied().collect::<Vec<_>>(), ["d"]);
    assert_eq!((a.first(), BTreeSet::<&str>::new().first()), (Some(&"a"), None));
}
#[test]
fn heaps() {
    assert_eq!(smallest(&[5, 2, 5, 0]), [(0, 3), (2, 1), (5, 0), (5, 2)]);
    assert_eq!(smallest(&[]), []);
    assert!(Reverse(1) > Reverse(2));
}
#[test]
fn kept_iterators() {
    assert_eq!(pairs(&["-a", "b", "c", "-d"]), ["-a=b", "c", "-d"]);
    assert_eq!(pairs(&[]), Vec::<String>::new());
}
#[test]
fn slices() {
    let mut bytes = [1u8, 2, 3, 4, 5];
    let (groups, rest) = bytes.as_chunks::<2>();
    assert_eq!((groups, rest), (&[[1, 2], [3, 4]][..], &[5][..]));
    assert_eq!((groups.len(), groups.as_flattened()), (2, &[1, 2, 3, 4][..]));
    assert_eq!((bytes.last_chunk::<2>(), bytes.last_chunk::<6>()), (Some(&[4, 5]), None));
    for part in bytes.chunks_mut(2) {
        part[0] = part.len() as u8;
    }
    assert_eq!(bytes, [2, 2, 2, 4, 1]);
}
#[test]
#[should_panic(expected = "chunk size must be non-zero")]
fn no_chunks() {
    let size = Vec::<u8>::new().len();
    for part in [1u8].chunks_mut(size) {
        part[0] = 0;
    }
}
