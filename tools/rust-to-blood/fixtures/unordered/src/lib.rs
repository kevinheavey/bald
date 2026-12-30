//! Loops over hash tables that hide the order of their items, and entries of tables that hold references.
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::hash::BuildHasher;

fn numbers() -> FxHashMap<u32, u64> {
    (0..40u32).map(|i| (i * 7 % 41, u64::from(i) << 57)).collect()
}

#[test]
fn numbers_that_add_up() {
    let map = numbers();
    let (mut sum, mut bits, mut odd) = (0u64, vec![0u8; 8], 0);
    for (&key, value) in &map {
        if key == 9 {
            continue;
        }
        sum += value.wrapping_mul(u64::from(key));
        bits[(key / 8 % 8) as usize] |= 1 << (key % 8);
        for digit in key.to_string().bytes() {
            if digit == b'7' {
                break;
            }
            odd += usize::from(digit % 2 == 1);
        }
    }
    assert_eq!((sum, bits, odd), (14699749183737298944, vec![255, 253, 255, 255, 251, 1, 0, 0], 34));
}

#[test]
fn sets_that_only_grow() {
    let map = numbers();
    let (mut seen, mut left) = (BTreeSet::new(), (0..50u32).collect::<FxHashSet<_>>());
    let mut turned = FxHashMap::default();
    for (key, value) in map.iter() {
        left.remove(key);
        if value % 3 == 0 {
            seen.insert(key % 10);
        }
        turned.insert(*key, value >> 57);
    }
    let mut left: Vec<_> = left.into_iter().collect();
    left.sort_unstable();
    assert_eq!(left, [34, 41, 42, 43, 44, 45, 46, 47, 48, 49]);
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), [0, 1, 2, 3, 4, 5, 6, 7]);
    assert_eq!((turned.len(), turned[&7]), (40, 1));
}

#[test]
fn a_list_that_a_loop_uses_up() {
    let mut map = numbers();
    let dead: Vec<u32> = map.iter().filter(|(k, _)| *k % 2 == 0).map(|(&k, _)| k).collect();
    for key in dead {
        map.remove(&key);
    }
    assert_eq!((map.len(), map.contains_key(&3), map.contains_key(&4)), (20, true, false));
}

#[test]
fn folds() {
    let set: FxHashSet<u64> = (1..30).map(|i| i * i).collect();
    assert_eq!(set.iter().fold(0u64, |bits, name| bits | 1 << (name % 64)), 0x0202_0212_0203_0213);
    let (bits, most) = set.iter().fold((0u64, 0), |(bits, most), n| (bits ^ n, u64::max(most, *n)));
    assert_eq!((bits, most), (965, 841));
    assert!(set.iter().all(|n| *n > 0) && !set.iter().any(|n| *n == 5));
    let other: FxHashSet<u64> = [4, 2].into_iter().collect();
    assert!(set.iter().chain(other.iter()).copied().all(|n| n < 900));
    assert_eq!(set.iter().chain(&other).count(), 31);
    assert!(!set.is_disjoint(&other));
}

#[test]
fn changed_in_place() {
    let mut map = numbers();
    for value in map.values_mut() {
        *value >>= 57;
    }
    for (key, value) in &mut map {
        if key % 2 == 0 {
            *value = 100;
        }
    }
    let mut pairs: Vec<(u32, u64)> = map.clone().into_iter().collect();
    pairs.sort_unstable();
    assert_eq!(pairs[..4], [(0, 100), (1, 6), (2, 100), (3, 18)]);
    let mut values: Vec<u64> = map.into_values().collect();
    values.sort_unstable();
    assert_eq!((values.len(), values[0], values[39]), (40, 1, 100));
    let mut names: FxHashMap<Vec<u8>, bool> =
        [&b"a"[..], b"bc", b""].into_iter().map(|n| (n.to_vec(), false)).collect();
    let mut remaining = 3;
    for (name, seen) in &mut names {
        if name.is_empty() {
            continue;
        }
        *seen = name.len() == 2;
        remaining -= 1;
    }
    assert_eq!((remaining, names[&b"bc"[..]], names[&b"a"[..]]), (1, true, false));
}

#[test]
fn given_away() {
    let words = ["one", "two", "three", "four"];
    let map: FxHashMap<String, Vec<usize>> = words.iter().map(|w| (w.to_string(), vec![w.len(); 2])).collect();
    let mut lens: Vec<usize> = map.clone().into_values().flatten().collect();
    lens.sort_unstable();
    assert_eq!(lens, [3, 3, 3, 3, 4, 4, 5, 5]);
    let mut keys: Vec<String> = map.into_iter().filter(|(_, v)| v[0] == 3).map(|(k, _)| k).collect();
    keys.sort_unstable();
    assert_eq!(keys, ["one", "two"]);
}

#[test]
fn retained() {
    let mut map = numbers();
    map.retain(|k, v| {
        *v = v.wrapping_add(1);
        k % 3 == 0 && *v != 1
    });
    assert_eq!((map.len(), map.get(&3), map.get(&0)), (13, Some(&((18u64 << 57) + 1)), None));
    let mut set: FxHashSet<u8> = (0..20).collect();
    set.retain(|x| x % 5 == 0);
    assert_eq!((set.len(), set.contains(&15), set.contains(&16)), (4, true, false));
}

fn first<'a>(aliases: &[(&'a [u8], &'a [u8])]) -> FxHashMap<&'a [u8], &'a [u8]> {
    let mut targets = FxHashMap::default();
    for &(alias, target) in aliases {
        targets.entry(alias).or_insert(target);
    }
    targets
}

#[test]
fn entries_of_references() {
    let pairs = [(&b"a"[..], &b"x"[..]), (b"b", b"y"), (b"a", b"z")];
    let targets = first(&pairs);
    assert_eq!((targets.len(), targets[&b"a"[..]], targets[&b"b"[..]]), (2, &b"x"[..], &b"y"[..]));
    let mut waiting = FxHashMap::<&[u8], Vec<&[u8]>>::default();
    for &(from, to) in &pairs {
        waiting.entry(from).or_default().push(to);
    }
    assert_eq!((waiting[&b"a"[..]].as_slice(), waiting.len()), (&[&b"x"[..], b"z"][..], 2));
    let mut once: FxHashMap<&[u8], Option<usize>> = FxHashMap::default();
    let mut spans: FxHashMap<(u16, &[u8]), (u32, u32)> = FxHashMap::default();
    for (i, (name, _)) in pairs.iter().enumerate() {
        once.entry(name).and_modify(|n| *n = None).or_insert(Some(i));
        let (start, end) = (9 - i as u32, i as u32);
        spans.entry((1, name)).and_modify(|s| *s = (s.0.min(start), s.1.max(end))).or_insert((start, end));
    }
    assert_eq!((once[&b"a"[..]], once[&b"b"[..]]), (None, Some(1)));
    assert_eq!((spans[&(1, &b"a"[..])], spans[&(1, &b"b"[..])]), ((7, 2), (8, 1)));
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Key {
    section: Option<u16>,
    id: [u8; 4],
}

#[test]
fn keys() {
    let mut map: FxHashMap<Key, u8> = FxHashMap::default();
    let mut pairs: FxHashSet<(u64, Option<u16>)> = FxHashSet::default();
    for i in 0..9u8 {
        let section = (i % 3 != 0).then_some(u16::from(i % 3));
        *map.entry(Key { section, id: [i / 6, 0, 0, 1] }).or_default() += i;
        pairs.insert((1, section));
    }
    assert_eq!((map.len(), pairs.len()), (6, 3));
    assert_eq!(map[&Key { section: None, id: [0, 0, 0, 1] }], 3);
    assert_eq!(map[&Key { section: Some(2), id: [1, 0, 0, 1] }], 8);
    assert!(pairs.contains(&(1, None)) && !pairs.contains(&(2, None)));
}

#[test]
fn a_hash_at_once() {
    let one = FxBuildHasher.hash_one(b"name".as_slice());
    let mut hasher = FxBuildHasher.build_hasher();
    std::hash::Hash::hash(b"name".as_slice(), &mut hasher);
    assert_eq!(one, std::hash::Hasher::finish(&hasher));
    assert_ne!(one, FxBuildHasher.hash_one(b"nam".as_slice()));
}

/// Blood lends no value of a map whose keys are references.
pub fn lent(map: &mut FxHashMap<&[u8], bool>) {
    for (name, seen) in map {
        *seen = name.is_empty();
    }
}
pub fn mixed(map: &FxHashMap<u32, u64>) -> u64 {
    let mut n = 1u64;
    for value in map.values() {
        n += value;
        n *= 3;
    }
    n
}
pub fn peeked(map: &FxHashMap<u32, u64>) -> u64 {
    let (mut n, mut most) = (0u64, 0);
    for value in map.values() {
        n += value;
        most |= n;
    }
    most
}
pub fn stops(map: &FxHashMap<u32, u64>) -> u64 {
    let mut n = 0u64;
    for value in map.values() {
        if *value == 7 {
            break;
        }
        n += value;
    }
    n
}
pub fn last(map: &FxHashMap<u32, u64>) -> FxHashMap<u64, u32> {
    let mut turned = FxHashMap::default();
    for (key, value) in map {
        turned.insert(*value, *key);
    }
    turned
}
pub fn less(map: &FxHashMap<u32, u64>) -> u64 {
    map.values().fold(0, |n, value| value.wrapping_sub(n))
}
pub fn counted(map: &mut FxHashMap<u32, u64>) {
    let mut turn = 0;
    map.retain(|_, _| {
        turn += 1;
        turn < 3
    });
}
/// Each key's list grows by its own.
fn joined(parts: Vec<FxHashMap<u32, Vec<u64>>>) -> FxHashMap<u32, Vec<u64>> {
    let mut all: FxHashMap<u32, Vec<u64>> = FxHashMap::default();
    let mut sizes: FxHashMap<u32, usize> = FxHashMap::default();
    for part in parts {
        for (key, values) in part {
            *sizes.entry(key).or_default() += values.len();
            all.entry(key).or_insert_with(Vec::new).extend(values);
        }
    }
    all.retain(|key, _| sizes[key] > 1);
    all
}
/// Here the values for one key come in the order of the others.
fn by_size(part: FxHashMap<u32, Vec<u64>>) -> FxHashMap<usize, Vec<u32>> {
    let mut all: FxHashMap<usize, Vec<u32>> = FxHashMap::default();
    for (key, values) in part {
        all.entry(values.len()).or_default().push(key);
    }
    all
}
#[test]
fn own_lists() {
    let part = |of: &[(u32, u64)]| of.iter().map(|&(k, v)| (k, vec![v, v + 1])).collect::<FxHashMap<_, _>>();
    let all = joined(vec![part(&[(1, 10), (2, 20)]), part(&[(2, 30), (3, 40)]), FxHashMap::from_iter([(4, vec![5])])]);
    assert_eq!((all.len(), &all[&1], &all[&2], &all[&3]), (3, &vec![10, 11], &vec![20, 21, 30, 31], &vec![40, 41]));
}
#[test]
fn others_lists() {
    assert_eq!(by_size(FxHashMap::from_iter([(4, vec![5])]))[&1], [4]);
}
