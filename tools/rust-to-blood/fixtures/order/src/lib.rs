//! Blood's hash tables have another order than Rust's. It may be used only where it can't be seen.
use std::cell::Cell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Id(u32);

fn set() -> HashSet<u32> {
    [30, 5, 99, 12, 7, 64].into_iter().collect()
}
fn names() -> HashMap<String, u32> {
    [("b", 2), ("a", 1), ("d", 4), ("c", 3)].into_iter().map(|(k, v)| (k.to_owned(), v)).collect()
}

#[test]
fn sorted() {
    let set = set();
    let mut list: Vec<u32> = set.iter().filter(|&&n| n != 12).map(|n| n * 2).collect();
    list.sort_unstable();
    list.dedup();
    assert_eq!(list, [10, 14, 60, 128, 198]);
    let map = names();
    let mut pairs: Vec<(&String, &u32)> = map.iter().collect();
    assert_eq!((pairs.len(), pairs.is_empty()), (4, false));
    pairs.retain(|(_, n)| **n != 3);
    pairs.sort();
    assert_eq!(pairs.iter().map(|(k, v)| format!("{k}{v}")).collect::<Vec<_>>(), ["a1", "b2", "d4"]);
    let mut keys: Vec<_> = map.keys().cloned().collect();
    keys.sort();
    assert_eq!(keys, ["a", "b", "c", "d"]);
}
#[test]
fn numbers() {
    let (set, map) = (set(), names());
    assert_eq!((set.iter().min(), set.iter().copied().max()), (Some(&5), Some(99)));
    assert_eq!((set.iter().sum::<u32>(), set.iter().filter(|n| **n % 2 == 0).count()), (217, 3));
    assert_eq!((map.values().sum::<u32>(), map.values().product::<u32>(), map.keys().count()), (10, 24, 4));
    let limit = 20;
    assert_eq!(set.iter().filter_map(|&n| (n > limit).then_some(Id(n))).min(), Some(Id(30)));
}
#[test]
fn collections() {
    let (set, map) = (set(), names());
    let tree: BTreeSet<Id> = set.iter().map(|&n| Id(n / 10)).collect();
    assert_eq!(tree.into_iter().collect::<Vec<_>>(), [Id(0), Id(1), Id(3), Id(6), Id(9)]);
    let ordered: BTreeMap<&String, &u32> = map.iter().collect();
    assert_eq!(format!("{ordered:?}"), r#"{"a": 1, "b": 2, "c": 3, "d": 4}"#);
    let mut more: HashSet<u32> = HashSet::from([1]);
    more.extend(&set);
    more.extend(set.iter().map(|n| n + 1));
    assert_eq!((more.len(), more.contains(&65), more.contains(&64), more.contains(&66)), (13, true, true, false));
    let mut heap: BinaryHeap<Reverse<u32>> = set.iter().map(|&n| Reverse(n)).collect();
    assert_eq!((heap.pop().map(|r| r.0), heap.pop().unwrap().0), (Some(5), 7));
}
#[derive(Default)]
struct Queue {
    heap: BinaryHeap<Reverse<(u32, usize)>>,
    live: usize,
}
impl Queue {
    fn refill<'a>(&mut self, ids: impl IntoIterator<Item = &'a u32>) {
        let mut entries = std::mem::take(&mut self.heap).into_vec();
        entries.clear();
        entries.extend(ids.into_iter().filter_map(|&id| Some(Reverse((id.checked_sub(7)?, id as usize)))));
        self.live = entries.len();
        self.heap = BinaryHeap::from(entries);
    }
    fn compact(&mut self, keep: &impl Fn(u32) -> bool) {
        let mut entries = std::mem::take(&mut self.heap).into_vec();
        entries.retain_mut(|Reverse((n, id))| {
            if !keep(*n) {
                return false;
            }
            if *id == 99 {
                *n = 1;
            }
            true
        });
        self.live = entries.len();
        self.heap = BinaryHeap::from(entries);
    }
}
#[test]
fn heaps() {
    let mut queue = Queue::default();
    queue.refill(&set());
    assert_eq!(queue.live, 5);
    let limit = 5;
    queue.compact(&|n| n != limit);
    assert_eq!(queue.live, 4);
    let mut order = Vec::new();
    while let Some(Reverse(entry)) = queue.heap.pop() {
        order.push(entry);
    }
    assert_eq!(order, [(0, 7), (1, 99), (23, 30), (57, 64)]);
}

struct Chosen {
    of: Vec<u32>,
    taken: Vec<bool>,
}
impl Chosen {
    fn free(&self, id: u32) -> Option<u32> {
        let &member = self.of.get(id as usize)?;
        (!self.taken[member as usize]).then_some(member)
    }
    fn next(&mut self, ids: &HashSet<u32>) -> Option<u32> {
        let member = ids.iter().filter_map(|&id| self.free(id)).min()?;
        self.taken[member as usize] = true;
        Some(member)
    }
    pub fn takes(&mut self, ids: &HashSet<u32>) -> Option<u32> {
        ids.iter().map(|&id| std::mem::replace(&mut self.of[0], id)).min()
    }
    pub fn takes_deep(&mut self, ids: &HashSet<u32>) -> Option<u32> {
        ids.iter().filter_map(|_| self.pop()).min()
    }
    fn pop(&mut self) -> Option<u32> {
        self.of.pop()
    }
}
#[test]
fn read_through_a_change() {
    let mut chosen = Chosen { of: vec![3, 1, 2, 1], taken: vec![false; 4] };
    let ids = HashSet::from([0, 1, 3, 9]);
    assert_eq!((chosen.next(&ids), chosen.next(&ids), chosen.next(&ids)), (Some(1), Some(3), None));
}

// Each of these could show the order.
pub fn ties(set: &HashSet<u32>) -> Vec<u32> {
    let mut list: Vec<u32> = set.iter().copied().collect();
    list.sort_by_key(|n| n % 10);
    list
}
/// Names that are equal but not the same.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Loose(u32);
impl PartialOrd for Loose {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Loose {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.0 % 10).cmp(&(other.0 % 10))
    }
}
pub fn loose(set: &HashSet<Loose>) -> Vec<Loose> {
    let mut list: Vec<Loose> = set.iter().copied().collect();
    list.sort();
    list
}
pub fn unsorted(set: &HashSet<u32>) -> Vec<u32> {
    set.iter().copied().collect()
}
pub fn early(set: &HashSet<u32>) -> u32 {
    for &n in set {
        if n > 10 {
            return n;
        }
    }
    0
}
pub fn found(set: &HashSet<u32>) -> Option<&u32> {
    set.iter().find(|n| **n > 10)
}
pub fn looped(set: &HashSet<u32>, out: &mut Vec<u32>) {
    for &n in set {
        out.push(n);
    }
}
pub fn pushes(set: &HashSet<u32>, out: &mut Vec<u32>) -> usize {
    set.iter()
        .filter(|n| {
            out.push(**n);
            true
        })
        .count()
}
pub fn counts(set: &HashSet<u32>) -> u32 {
    let mut n = 0;
    set.iter()
        .map(move |x| {
            n += 1;
            n * x
        })
        .sum()
}
pub fn cells(set: &HashSet<u32>, last: &Cell<u32>) -> Option<u32> {
    set.iter().map(|x| last.replace(*x)).max()
}
fn note(last: &Cell<u32>, x: u32) -> u32 {
    last.set(x);
    x
}
pub fn deep_cells(set: &HashSet<u32>, last: &Cell<u32>) -> Option<u32> {
    set.iter().map(|x| note(last, *x)).max()
}
pub fn prints(set: &HashSet<u32>) -> usize {
    set.iter()
        .filter(|n| {
            println!("{n}");
            true
        })
        .count()
}
pub fn numbered(set: &HashSet<u32>) -> usize {
    set.iter().enumerate().map(|(i, n)| i * *n as usize).sum()
}
pub fn some(set: &HashSet<u32>) -> u32 {
    set.iter().take(2).sum()
}
pub fn read_first(set: &HashSet<u32>) -> (u32, usize) {
    let mut list: Vec<u32> = set.iter().copied().collect();
    let first = list[0];
    list.sort_unstable();
    (first, list.len())
}
pub fn sometimes(set: &HashSet<u32>, sort: bool) -> u32 {
    let mut list: Vec<u32> = set.iter().copied().collect();
    if sort {
        list.sort_unstable();
    }
    list[0]
}
pub fn lent(set: &HashSet<u32>) -> usize {
    let list: Vec<u32> = set.iter().copied().collect();
    let first = || list[0] as usize;
    first()
}
pub fn picky(set: &HashSet<u32>) -> usize {
    let mut list: Vec<u32> = set.iter().copied().collect();
    let mut seen = 0;
    list.retain(|n| {
        seen += 1;
        seen > 2 || *n > 50
    });
    list.len()
}
pub fn turns(sets: &[HashSet<u32>]) -> Vec<u32> {
    let mut list = Vec::new();
    for set in sets {
        list.extend(set.iter().copied());
        list.push(0);
    }
    list
}
pub fn last_wins(map: &HashMap<u32, u32>) -> BTreeMap<u32, u32> {
    map.iter().map(|(k, v)| (k / 10, *v)).collect()
}
pub fn heap_list(heap: BinaryHeap<u32>) -> Vec<u32> {
    heap.into_vec()
}
pub fn heap_first(heap: BinaryHeap<u32>) -> u32 {
    let list = heap.into_vec();
    list[1]
}
pub fn given(set: &HashSet<u32>, f: fn(u32) -> u32) -> Option<u32> {
    set.iter().map(|n| f(*n)).max()
}
pub fn chained(set: &HashSet<u32>) -> Vec<u32> {
    let mut list: Vec<u32> = [0].into_iter().chain(set.iter().copied()).collect();
    list.reverse();
    list
}
#[test]
fn near_misses() {
    let (set, map, cell) = (HashSet::from([12]), HashMap::from([(12, 3)]), Cell::new(1));
    let mut chosen = Chosen { of: vec![3, 1], taken: vec![] };
    assert_eq!((chosen.takes(&set), chosen.takes_deep(&set)), (Some(3), Some(1)));
    let mut out = Vec::new();
    looped(&set, &mut out);
    assert_eq!((ties(&set), unsorted(&set), early(&set), found(&set)), (vec![12], vec![12], 12, Some(&12)));
    assert_eq!((pushes(&set, &mut out), counts(&set), numbered(&set), some(&set)), (1, 12, 0, 12));
    assert_eq!((cells(&set, &cell), deep_cells(&set, &cell), prints(&set)), (Some(1), Some(12), 1));
    assert_eq!((read_first(&set), sometimes(&set, true), lent(&set), picky(&set)), ((12, 1), 12, 12, 0));
    assert_eq!(
        (turns(&[set.clone()]), last_wins(&map)[&1], given(&set, u32::reverse_bits)),
        (vec![12, 0], 3, Some(805_306_368))
    );
    assert_eq!((heap_list(BinaryHeap::from([1])), heap_first(BinaryHeap::from([1, 2]))), (vec![1], 1));
    assert_eq!((loose(&HashSet::from([Loose(1)])).len(), chained(&set), out), (1, vec![12, 0], vec![12, 12]));
}
