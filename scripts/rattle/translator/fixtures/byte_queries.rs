//! Borrowed lookups must keep the key's storage, equality, hash and ordering.
use bstr::{BStr, BString, ByteSlice};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::Index;

fn once<'a>(key: &'a BStr, calls: &Cell<usize>) -> &'a BStr {
    calls.set(calls.get() + 1);
    key
}

struct Inspect;
impl Inspect {
    // Same spelling and receiver as a static HashMap call, but this
    // parameter is passed to the client's own function.
    fn get(table: &HashMap<BString, usize>, key: &BStr) -> usize {
        table.len() + key.len()
    }
}

fn check(corpus: &[Vec<u8>], raw: &[u8]) {
    let mut hashes = HashMap::new();
    let mut values = HashSet::new();
    let mut tree = BTreeMap::new();
    let mut views = BTreeSet::new();
    let mut boxes = BTreeSet::new();
    let mut loans = HashMap::new();
    for (i, bytes) in corpus.iter().enumerate() {
        let key = bytes.as_bstr();
        hashes.insert(key.to_owned(), i);
        values.insert(key.to_owned());
        tree.insert(key.to_owned(), i);
        views.insert(key);
        let owner: Box<BStr> = bytes.clone().into_boxed_slice().into();
        boxes.insert(owner);
        loans.insert(key, i);
    }
    let calls = Cell::new(0);
    let query = BStr::new(raw);
    assert_eq!(Inspect::get(&hashes, query), hashes.len() + raw.len());
    let found = HashMap::get(&hashes, once(query, &calls)).copied();
    assert_eq!(found, BTreeMap::get(&tree, once(query, &calls)).copied());
    assert_eq!(found, HashMap::get(&loans, query).copied());
    assert_eq!(found.is_some(), HashSet::contains(&values, query));
    assert_eq!(found.is_some(), BTreeSet::contains(&views, query));
    assert_eq!(found.is_some(), BTreeSet::get(&boxes, query).is_some());
    assert_eq!(calls.get(), 2);
    let mut previous = None;
    if let Some(i) = found {
        assert_eq!(hashes[query], i);
        assert_eq!(loans[query], i);
        assert_eq!(tree[query], i);
        assert_eq!(*Index::index(&tree, query), i);
        let (key, _) = BTreeMap::get_key_value(&tree, query).unwrap();
        previous = Some(key.as_ptr());
        *BTreeMap::get_mut(&mut tree, query).unwrap() += 1;
        *HashMap::get_mut(&mut hashes, query).unwrap() += 1;
    }
    let mut suffix = tree.split_off(once(query, &calls));
    let mut other = BTreeSet::split_off(&mut views, query);
    let below = tree.len();
    assert_eq!(below, views.len());
    assert_eq!(suffix.len(), other.len());
    assert_eq!(calls.get(), 3);
    let from_tree = BTreeMap::remove_entry(&mut suffix, query);
    let from_hash = HashMap::remove_entry(&mut hashes, query);
    assert_eq!(from_tree, from_hash);
    let from_set: Option<BString> = HashSet::take(&mut values, query);
    let from_view = BTreeSet::take(&mut other, query);
    let from_box = boxes.take(query);
    assert_eq!(previous, from_tree.as_ref().map(|(key, _)| key.as_ptr()));
    assert_eq!(from_set.is_some(), found.is_some());
    assert_eq!(from_box.is_some(), found.is_some());
    assert_eq!(from_view.is_some(), found.is_some());
    assert!(!suffix.contains_key(query));
    assert!(!other.contains(query));
    assert!(!boxes.contains(query));
    println!("{query:?} {below} {found:?} {from_tree:?} {from_set:?} {from_view:?} {from_box:?}");
}

fn main() {
    let mut corpus = vec![vec![], vec![0], vec![0, 0], vec![255], vec![255, 255], vec![255, 0, 128]];
    for byte in 0..=255u8 {
        if byte % 3 != 1 {
            corpus.push(vec![byte, 0, 128]);
        }
    }
    check(&corpus, &[]);
    for byte in 0..=255u8 {
        check(&corpus, &[byte]);
        check(&corpus, &[byte, 0, 128]);
        check(&corpus, &[byte, 0, 128, 0]);
    }
}
