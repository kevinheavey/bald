//! `Option<&mut T>` from a search, and keys that Blood's own tables did not take.
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq)]
pub struct Row {
    name: String,
    size: u64,
}

fn rows() -> Vec<Row> {
    ["a", "bb", "cc"].iter().map(|n| Row { name: n.to_string(), size: n.len() as u64 }).collect()
}

/// The first of several.
pub fn grow(rows: &mut [Row], size: u64) -> bool {
    if let Some(row) = rows.iter_mut().find(|row| row.size == size) {
        row.size += 10;
        row.name.push('!');
        return true;
    }
    false
}

pub struct Libs(Vec<(PathBuf, bool)>);

impl Libs {
    pub fn add(&mut self, path: &Path, whole: bool) {
        if let Some((_, known)) = self.0.iter_mut().find(|(input, _)| input == path) {
            *known |= whole;
        } else {
            self.0.push((path.to_owned(), whole));
        }
    }
}

#[test]
fn the_first_that_fits() {
    let mut list = rows();
    assert!(grow(&mut list, 2));
    assert!(!grow(&mut list, 7) && !grow(&mut [], 1));
    assert_eq!(list.iter().map(|r| r.size).collect::<Vec<_>>(), [1, 12, 2]);
    assert_eq!((list[1].name.as_str(), list[2].name.as_str()), ("bb!", "cc"));
    let mut libs = Libs(Vec::new());
    for (path, whole) in [("x/y", false), ("z", false), ("x//y", true)] {
        libs.add(Path::new(path), whole);
    }
    assert_eq!(libs.0.iter().map(|l| l.1).collect::<Vec<_>>(), [true, false]);
}

#[test]
fn how_often_a_test_runs() {
    let mut list = [3, 5, 8, 5];
    let mut asked = 0;
    *list
        .iter_mut()
        .find(|x| {
            asked += 1;
            **x == 5
        })
        .unwrap() = 1;
    assert_eq!((list, asked), ([3, 1, 8, 5], 2));
    let found = list.iter_mut().find(|x| **x > 100).is_some();
    assert!(!found);
}

pub fn last_open(rows: &mut Vec<Row>, end: u64) -> u64 {
    let Some(last) = rows.last_mut().filter(|last| last.size < end && !last.name.is_empty()) else { return 0 };
    last.size += 1;
    last.size
}

#[test]
fn a_lookup_with_a_condition() {
    let mut list = rows();
    assert_eq!((last_open(&mut list, 3), last_open(&mut list, 3), last_open(&mut Vec::new(), 9)), (3, 0, 0));
    assert_eq!(list[2].size, 3);
}

pub fn slot(names: &mut [Option<u8>], index: usize, base: usize) {
    if let Some(slot) = index.checked_sub(base).and_then(|i| names.get_mut(i)) {
        slot.get_or_insert(index as u8);
    }
}

pub fn deep(groups: &mut [Vec<u32>], at: usize) -> Option<u32> {
    let item = groups.get_mut(at).and_then(|group| group.last_mut())?;
    *item += 1;
    Some(*item)
}

#[test]
fn a_lookup_in_what_was_found() {
    let mut names = [None, Some(7), None];
    for index in [1, 2, 3, 4, 5, 9] {
        slot(&mut names, index, 2);
    }
    assert_eq!(names, [Some(2), Some(7), Some(4)]);
    let mut groups = [vec![1, 2], vec![]];
    assert_eq!([0, 1, 2, 0].map(|at| deep(&mut groups, at)), [Some(3), None, None, Some(4)]);
    assert_eq!(groups[0], [1, 4]);
}

const BIG: u128 = 1 << 100;

#[test]
fn wide_keys() {
    let mut seen: HashMap<u128, u8> = HashMap::new();
    for key in [BIG, 1, BIG + 1, BIG, 1 << 64] {
        *seen.entry(key).or_insert(0) += 1;
    }
    assert_eq!((seen.len(), seen[&BIG], seen.get(&2)), (4, 2, None));
    let signed: HashSet<i128> = [-1, 1, -1].into_iter().collect();
    assert!(signed.len() == 2 && signed.contains(&-1) && !signed.contains(&(u64::MAX as i128)));
    let tree: BTreeMap<u128, &str> = [(BIG, "big"), (3, "three"), (u64::MAX as u128 + 1, "mid")].into_iter().collect();
    assert_eq!(tree.values().copied().collect::<Vec<_>>(), ["three", "mid", "big"]);
    assert_eq!(tree.range(4..=BIG).count(), 2);
    let order: BTreeSet<i128> = [4, -7, -(1 << 90), 0].into_iter().collect();
    assert_eq!(order.into_iter().collect::<Vec<_>>(), [-(1 << 90), -7, 0, 4]);
}

#[test]
fn paths_as_keys() {
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let new: Vec<bool> = ["a/b", "a//b", "a/./b", "a/b/", "a/../b", "/a/b"].map(|p| seen.insert(p.into())).to_vec();
    assert_eq!(new, [true, false, false, false, true, true]);
    assert!(seen.contains(Path::new("a//b/.")) && !seen.contains(Path::new("a")));
    let mut sizes: HashMap<PathBuf, u64> = HashMap::new();
    *sizes.entry(PathBuf::from("x")).or_default() += 5;
    *sizes.entry(PathBuf::from("./x")).or_default() += 6;
    *sizes.entry(PathBuf::from("x/")).or_default() += 7;
    assert_eq!((sizes.len(), sizes.get(Path::new("x"))), (2, Some(&12)));
}

#[test]
fn tables_of_texts_compare() {
    let names = String::from("ab cd");
    let mut a: HashSet<&str> = names.split(' ').collect();
    assert_eq!(a, ["cd", "ab", "cd"].into_iter().collect());
    a.insert("e");
    assert_ne!(a, HashSet::from(["ab", "cd"]));
}

#[test]
fn a_text_cut_by_a_test() {
    let cut = |s: &'static str| s.split_once([',', 'é']);
    assert_eq!((cut("a,b,c"), cut("aéb"), cut(","), cut("ab")), (Some(("a", "b,c")), Some(("a", "b")), Some(("", "")), None));
    assert_eq!("1a2b3".rsplit_once(|c: char| c.is_ascii_alphabetic()), Some(("1a2", "3")));
    assert_eq!("x\u{10FFFF}y".split_once(|c| c > 'z'), Some(("x", "y")));
}

/// The closure leaves early.
pub fn early(rows: &mut [Row], at: Option<usize>) -> bool {
    let row = at.and_then(|at| {
        if at == 9 {
            return None;
        }
        rows.get_mut(at)
    });
    row.is_some()
}

#[test]
fn an_entry_changed_or_made() {
    let mut roots: HashMap<&str, Option<usize>> = HashMap::new();
    for (i, name) in ["a", "b", "a", "c"].iter().enumerate() {
        roots.entry(name).and_modify(|n| *n = None).or_insert(Some(i));
    }
    assert_eq!((roots["a"], roots["b"], roots["c"], roots.len()), (None, Some(1), Some(3), 3));
    let mut runs: HashMap<(u32, Vec<u8>), (usize, usize)> = HashMap::new();
    let mut made = 0;
    let mut make = |i: usize| {
        made += 1;
        (i, i + 1)
    };
    for i in 0..5 {
        runs.entry((i as u32 % 2, vec![7])).and_modify(|(_, end)| *end = i + 1).or_insert(make(i));
    }
    // The value is made each time.
    assert_eq!((runs[&(0, vec![7])], runs[&(1, vec![7])], made), ((0, 5), (1, 4), 5));
    let mut lists: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
    for i in 0..5u8 {
        lists.entry(i % 2).and_modify(|l| l.push(i)).or_insert_with(|| vec![i, i]);
        lists.entry(9).and_modify(|l| l.clear()).or_default().push(i);
    }
    assert_eq!((&lists[&0][..], &lists[&1][..], &lists[&9][..]), (&[0, 0, 2, 4][..], &[1, 1, 3][..], &[4][..]));
}

fn number(text: &str) -> Result<u32, String> {
    text.parse().map_err(|_| format!("bad {text}"))
}

fn total(texts: &[&str]) -> Result<u32, String> {
    let first = texts.first().map(|t| number(t)).transpose()?;
    Ok(first.unwrap_or(0) + texts.get(1).map(|t| number(t)).transpose()?.unwrap_or(100))
}

#[test]
fn turned_inside_out() {
    assert_eq!((total(&["1", "2"]), total(&["5"]), total(&[])), (Ok(3), Ok(105), Ok(100)));
    assert_eq!(total(&["1", "x"]), Err("bad x".to_owned()));
    let owned: Option<Result<String, String>> = Some(Ok("a".to_owned()));
    assert_eq!(owned.transpose(), Ok(Some("a".to_owned())));
    let back = |x: Result<Option<u8>, u8>| x.transpose();
    assert_eq!((back(Ok(Some(1))), back(Ok(None)), back(Err(3))), (Some(Ok(1)), None, Some(Err(3))));
}

#[test]
fn made_from_items() {
    let set = HashSet::<u32>::from_iter([4, 5, 4]);
    assert!(set.len() == 2 && set.contains(&5));
    let list = Vec::from_iter(["b", "a"].iter().map(|s| s.len()));
    let tree = BTreeMap::from_iter([(2, 'x'), (1, 'y')]);
    assert_eq!((list, tree.into_values().collect::<String>()), (vec![1, 1], "yx".to_owned()));
}

fn records<const SIZE: usize>(len: usize) -> usize {
    parts(len, const { std::num::NonZeroUsize::new(SIZE).expect("no size") })
}

fn parts(len: usize, size: std::num::NonZeroUsize) -> usize {
    len / size
}

#[test]
fn a_constant_that_is_not_zero() {
    assert_eq!((records::<4>(17), records::<1>(3)), (4, 3));
}
