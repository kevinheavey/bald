//! Tables, trees, heaps and iterators that are kept, with keys that are views.
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};
use std::path::Path;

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
    let owned: BTreeMap<String, &str> = map.iter().map(|(k, v)| (format!("{k}{k}"), *v)).collect();
    assert_eq!(owned.get("bb"), Some(&"3"));
    assert_eq!(format!("{map:?} {:?}", owned.keys().collect::<BTreeSet<_>>()), r#"{"a": "4", "b": "3"} {"aa", "bb"}"#);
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
    let none: Vec<u8> = Vec::new();
    let size = none.len();
    for part in [1u8].chunks_mut(size) {
        part[0] = 0;
    }
}
fn reports(first: Option<u8>, last: Option<String>) -> impl Iterator<Item = String> {
    [first.map(|n| n.to_string()), None, last].into_iter().flatten()
}
#[test]
fn options() {
    let mut found = reports(Some(1), Some("b".into()));
    assert_eq!((found.next(), found.next(), found.next()), (Some("1".into()), Some("b".into()), None));
    assert_eq!(reports(None, None).count(), 0);
    let kept = [[1, 2], [3, 4]].into_iter().flatten().chain([5]);
    assert_eq!(kept.map(|n| n * 2).sum::<i32>(), 30);
}
#[test]
fn copied_positions() {
    let words = ["a", "b", "c", "d"];
    let mut all = words.iter().enumerate().skip(1).peekable();
    assert_eq!(all.peek(), Some(&(1, &"b")));
    let mut other = all.clone();
    assert_eq!((other.next(), other.next()), (Some((1, &"b")), Some((2, &"c"))));
    assert_eq!(all.next(), Some((1, &"b")));
    all = other;
    assert_eq!((all.next(), all.next()), (Some((3, &"d")), None));
    let mut chars = "xéz".chars();
    let copy = chars.clone();
    assert_eq!((chars.next_back(), copy.rev().collect::<String>()), (Some('z'), "zéx".into()));
    assert_eq!((1..=3).clone().map(|n| n + 1).collect::<Vec<u8>>(), [2, 3, 4]);
}
fn last_long<'a>(mut words: std::vec::IntoIter<&'a str>) -> (Option<usize>, Option<&'a str>) {
    words.next();
    (words.clone().rposition(|word| word.len() > 1), words.next())
}
#[test]
fn copies_of_owned_items() {
    assert_eq!(last_long(vec!["aa", "b", "cc", "d"].into_iter()), (Some(1), Some("b")));
    assert_eq!(last_long(vec!["aa"].into_iter()), (None, None));
    let names: Vec<&str> = ["a b", "", "c"].into_iter().flat_map(str::split_whitespace).chain(["d"]).collect();
    assert_eq!(names, ["a", "b", "c", "d"]);
}
#[test]
fn equal_paths() {
    // `a//b` and `a/b` are one path. A tree that is collected keeps the last, and `insert` the first.
    let (one, two) = (Path::new("a//b"), Path::new("a/b"));
    let bytes = (vec![1u8], vec![2u8, 3]);
    let mut files: BTreeMap<&Path, &Vec<u8>> = [(one, &bytes.0), (two, &bytes.1)].into_iter().collect();
    let shown = |files: &BTreeMap<&Path, &Vec<u8>>| {
        files.iter().map(|(k, v)| format!("{}={}", k.display(), v.len())).collect::<Vec<_>>()
    };
    assert_eq!(shown(&files), ["a/b=2"]);
    assert_eq!(format!("{files:?}"), r#"{"a/b": [2, 3]}"#);
    files.insert(one, &bytes.0);
    assert_eq!(shown(&files), ["a/b=1"]);
    assert_eq!((files.get(one).map(|v| v.to_vec()), files.contains_key(Path::new("a"))), (Some(vec![1]), false));
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Kind {
    Plain,
    Numbered(u8),
}
#[test]
fn tables() {
    let mut map: HashMap<String, Vec<u8>> = HashMap::with_capacity(4);
    assert_eq!(map.insert("a".into(), vec![1]), None);
    assert_eq!(map.insert("a".into(), vec![2]), Some(vec![1]));
    assert_eq!((map.get("a").map(Vec::len), map.contains_key("b"), map["a"][0]), (Some(1), false, 2));
    assert_eq!((map.remove("a"), map.remove("a"), map.is_empty()), (Some(vec![2]), None, true));
    let mut kinds = HashSet::from([Kind::Plain, Kind::Numbered(1)]);
    assert_eq!((kinds.insert(Kind::Numbered(1)), kinds.insert(Kind::Numbered(2))), (false, true));
    assert_eq!((kinds.contains(&Kind::Plain), kinds.remove(&Kind::Plain), kinds.len()), (true, true, 2));
}
#[test]
#[should_panic(expected = "no entry found for key")]
fn no_entry() {
    let map: HashMap<&str, u8> = HashMap::from([("a", 1)]);
    assert_eq!(map["a"], 1);
    let _ = map["b"] + 1;
}
#[test]
fn bounds() {
    use std::ops::Bound::{Excluded, Included, Unbounded};
    let mut tree: BTreeSet<u8> = (1..6).collect();
    assert_eq!(tree.range((Excluded(1), Included(3))).copied().collect::<Vec<_>>(), [2, 3]);
    assert_eq!(tree.range((Excluded(3), Unbounded)).copied().collect::<Vec<_>>(), [4, 5]);
    assert_eq!(tree.range(3..).take(2).copied().collect::<Vec<_>>(), [3, 4]);
    assert_eq!((tree.pop_first(), tree.pop_last(), tree.first(), tree.last()), (Some(1), Some(5), Some(&2), Some(&4)));
    tree.extend([9, 2]);
    assert_eq!((tree.len(), tree.range(5..).next(), tree.range(10..).next()), (4, Some(&9), None));
}
#[test]
#[should_panic(expected = "range start and end are equal and excluded in BTreeSet")]
fn excluded_bounds() {
    use std::ops::Bound::Excluded;
    let _ = BTreeSet::from([1]).range((Excluded(1), Excluded(1))).count();
}
#[test]
fn heap_order() {
    let mut heap = BinaryHeap::from(vec![3, 1, 2]);
    heap.push(5);
    assert_eq!((heap.peek(), heap.len()), (Some(&5), 4));
    assert_eq!((heap.pop(), heap.into_sorted_vec()), (Some(5), vec![1, 2, 3]));
    let mut words: BinaryHeap<(u8, String)> = [(1, "b".into()), (1, "a".into()), (0, "z".into())].into_iter().collect();
    assert_eq!(words.pop().unwrap().1, "b");
    words.clear();
    assert!(words.is_empty() && words.pop().is_none());
}
#[test]
fn ends_of_slices() {
    let bytes = [1u8, 2, 3];
    assert_eq!(bytes.split_last_chunk::<2>(), Some((&[1][..], &[2, 3])));
    assert_eq!(bytes.split_first_chunk::<3>(), Some((&[1, 2, 3], &[][..])));
    assert_eq!((bytes.split_first_chunk::<4>(), bytes.last_chunk::<0>()), (None, Some(&[])));
}
fn halves(bytes: &[u8]) -> (usize, u8, usize) {
    let groups = bytes.as_chunks::<2>().0;
    let whole = &bytes[..groups.as_flattened().len()];
    (bytes.as_chunks::<4>().0.len(), whole.as_chunks::<2>().0[1][0], bytes.as_chunks::<4>().1.len())
}
#[test]
fn halves_of_chunks() {
    assert_eq!(halves(&[1, 2, 3, 4, 5]), (1, 3, 1));
    assert_eq!(halves(&[0; 4]), (1, 0, 0));
}
#[test]
fn loops_over_options() {
    let mut found = Vec::new();
    'outer: for n in 0..5 {
        for x in [n].first().copied() {
            if x == 1 {
                continue;
            }
            for y in 0..4 {
                if y == 2 {
                    continue;
                }
                if x == 3 && y == 1 {
                    continue 'outer;
                }
                found.push(x * 10 + y);
            }
            found.push(100 + x);
        }
        found.push(200 + n);
    }
    assert_eq!(found, [0, 1, 3, 100, 200, 201, 20, 21, 23, 102, 202, 30, 40, 41, 43, 104, 204]);
}
#[test]
fn retained() {
    let mut list = vec![(1u8, "a".to_owned()), (2, "b".into()), (3, "c".into()), (4, "d".into())];
    let mut looked = 0;
    list.retain_mut(|(n, text)| {
        looked += 1;
        if *n == 3 {
            text.push('!');
            return true;
        }
        *n += 1;
        *n % 2 == 1
    });
    assert_eq!((looked, format!("{list:?}")), (4, r#"[(3, "b"), (3, "c!"), (5, "d")]"#.to_owned()));
    let mut tree = BTreeMap::from([(1u8, vec![1u8]), (2, vec![2]), (3, vec![3]), (4, vec![])]);
    let odd = |n: u8| n % 2 == 1;
    tree.retain(|&k, v| {
        v.push(k);
        v.len() == 1 || odd(k)
    });
    assert_eq!(format!("{tree:?}"), "{1: [1, 1], 3: [3, 3], 4: [4]}");
}
struct Span<'a> {
    text: &'a str,
    size: u32,
}
fn sizes(spans: &[Span]) -> u32 {
    spans.iter().map(|s| s.size * s.text.len() as u32).sum()
}
#[test]
fn small_parts_of_std() {
    let span = Span { text: "abc", size: 4 };
    assert_eq!((sizes(std::slice::from_ref(&span)), span.size), (12, 4));
    let list = [7u32, 8, 10];
    assert_eq!((6..).zip(&list).filter(|&(i, &n)| i + 1 == n).count(), 2);
    assert_eq!(("--a--b".trim_start_matches("--"), "aaa".trim_start_matches("aa")), ("a--b", "a"));
    assert_eq!(
        (" x".trim_start_matches(""), "a::::".trim_end_matches("::"), "".trim_end_matches("a")),
        (" x", "a", "")
    );
}
#[test]
fn room() {
    let mut list: Vec<u64> = vec![1];
    assert!(list.try_reserve_exact(10).is_ok() && list.try_reserve(0).is_ok());
    let error = list.try_reserve_exact(usize::MAX).unwrap_err();
    assert_eq!(
        error.to_string(),
        "memory allocation failed because the computed capacity exceeded the collection's maximum"
    );
    let error = list.try_reserve(1 << 59).unwrap_err();
    assert_eq!(error.to_string(), "memory allocation failed because the memory allocator returned an error");
    assert_eq!(list, [1]);
}
fn ahead_pairs<'a>(mut args: impl Iterator<Item = &'a str>, most: usize) -> Vec<(&'a str, Option<&'a str>)> {
    let mut out = Vec::new();
    let first = args.next();
    out.extend(first.map(|x| (x, None)));
    let mut ahead = args.by_ref().take(most).peekable();
    while let Some(arg) = ahead.next() {
        out.push((arg, ahead.peek().copied()));
    }
    out
}
#[test]
fn lent_for_the_last_time() {
    let args = ["a", "b", "c", "d"];
    assert_eq!(ahead_pairs(args.into_iter(), 2), [("a", None), ("b", Some("c")), ("c", None)]);
    assert_eq!(ahead_pairs(args.into_iter(), 9).len(), 4);
}
fn entered(map: &mut HashMap<String, Vec<u8>>, key: &str, value: u8, most: usize) -> Result<usize, String> {
    use std::collections::hash_map::Entry;
    match map.entry(key.to_owned()) {
        Entry::Occupied(entry) if entry.key().len() > most => Err(format!("{} is long", entry.key())),
        Entry::Occupied(mut entry) => {
            let mut list = entry.get().clone();
            list.push(value);
            let old = entry.insert(list);
            Ok(old.len())
        }
        Entry::Vacant(entry) => {
            entry.insert(vec![value]);
            Ok(100)
        }
    }
}
#[test]
fn entries() {
    use std::collections::btree_map::Entry;
    let mut map = HashMap::new();
    let all: Vec<_> = ["a", "b", "a", "abc", "abc"].iter().map(|k| entered(&mut map, k, k.len() as u8, 2)).collect();
    assert_eq!(all, [Ok(100), Ok(100), Ok(1), Ok(100), Err("abc is long".to_owned())]);
    assert_eq!((map["a"].len(), map["b"].len(), map.len()), (2, 1, 3));
    let (mut tree, mut calls) = (BTreeMap::from([(3u32, 30u32)]), 0);
    let mut key = |k: u32| {
        calls += 1;
        k
    };
    for k in [3, 4, 3] {
        if let Entry::Vacant(slot) = tree.entry(key(k)) {
            slot.insert(k * 2);
        } else {
            tree.insert(k + 1, 0);
        }
        let seen = match tree.entry(k) {
            Entry::Vacant(_) => 0,
            Entry::Occupied(slot) if k == 4 => slot.remove(),
            Entry::Occupied(slot) => *slot.get(),
        };
        assert_eq!(seen, if k == 4 { 0 } else { 30 });
    }
    assert_eq!((calls, format!("{tree:?}")), (3, "{3: 30, 4: 0, 5: 0}".to_owned()));
}
struct Interned {
    names: Vec<HashMap<Box<[u8]>, usize>>,
    order: Vec<usize>,
}
impl Interned {
    fn add(&mut self, at: usize, name: &[u8]) -> Result<bool, String> {
        use std::collections::hash_map::Entry;
        let n = self.order.len();
        if let Entry::Vacant(entry) = self.names[at].entry(name.into()) {
            if entry.key().is_empty() {
                return Err("empty".into());
            }
            entry.insert(n);
            self.order.push(at);
        }
        Ok(match self.names[at + 1].entry(name[1..].into()) {
            Entry::Vacant(_) => true,
            Entry::Occupied(old) => *old.get() > n,
        })
    }
}
#[test]
fn entries_of_a_field() {
    let mut all = Interned { names: vec![HashMap::new(), HashMap::new()], order: Vec::new() };
    let seen: Vec<_> =
        [&b"ab"[..], b"ab", b"b"].iter().map(|name| all.add(0, name)).collect();
    assert_eq!(seen, [Ok(true), Ok(true), Ok(true)]);
    all.names[1].insert(b"b"[..].into(), 9);
    assert_eq!(all.add(0, b"ab"), Ok(true));
    all.names[1].insert(b"b"[..].into(), 1);
    assert_eq!((all.add(0, b"ab"), all.add(0, b"")), (Ok(false), Err("empty".into())));
    assert_eq!((all.order, all.names[0].len()), (vec![0, 0], 2));
}
struct Rest<'a>(&'a [u8]);
impl<'a> Rest<'a> {
    /// All that is left if it can't be split, and nothing after that.
    fn next(&mut self, n: usize) -> &'a [u8] {
        let Some((first, rest)) = self.0.split_at_checked(n) else {
            return std::mem::replace(&mut self.0, &[]);
        };
        self.0 = if first == b"end" { &[] } else { rest };
        first
    }
}
#[test]
fn nothing_left() {
    let text = b"abcendx".to_vec();
    let mut rest = Rest(&text);
    let parts = [rest.next(3), rest.next(3), rest.next(3)];
    assert_eq!((parts, rest.0), ([&b"abc"[..], b"end", b""], &[][..]));
    let mut short = Rest(&text[4..]);
    assert_eq!((short.next(4), short.next(0)), (&b"ndx"[..], &b""[..]));
}
#[test]
fn views_replaced() {
    let text = "a-b".to_owned();
    let mut kept = [&text[..1], "z"];
    let mut at = 0;
    let mut next = || {
        at += 1;
        at
    };
    let old = std::mem::replace(&mut kept[next()], &text[2..]);
    let both = std::mem::replace(&mut kept[0], old);
    assert_eq!((old, both, kept, at), ("z", "a", ["z", "b"], 1));
}
