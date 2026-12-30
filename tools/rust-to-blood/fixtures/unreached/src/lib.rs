//! Forms that Blood takes only when they are written in one way.
use std::collections::BTreeMap;

pub type Rows = [(&'static str, &'static [&'static str]); 3];
const ROWS: Rows = [("a", &["b", "c"]), ("b", &[]), ("c", &["a"])];

fn implied(name: &str) -> &'static [&'static str] {
    for (row, more) in ROWS {
        if row == name {
            return more;
        }
    }
    &[]
}

#[test]
fn a_table_with_lists_in_it() {
    assert_eq!(implied("a"), ["b", "c"]);
    assert_eq!(implied("b").len(), 0);
    assert_eq!(implied("d").len(), 0);
    let all: usize = ROWS.iter().map(|(name, more)| name.len() + more.len()).sum();
    assert_eq!(all, 6);
}

/// Two sources, one of which is checked in each turn.
fn differing<'a>(first: &'a [&'a str], second: &[Vec<u8>]) -> Result<Vec<String>, std::str::Utf8Error> {
    let mut seen: Vec<&str> = Vec::new();
    let mut twice = Vec::new();
    for text in first {
        if !seen.contains(text) {
            seen.push(text);
        }
    }
    for bytes in second {
        let text = std::str::from_utf8(bytes)?;
        if seen.contains(&text) {
            twice.push(format!("{text}/{}", seen.len()));
        } else {
            seen.push(text);
        }
    }
    Ok(twice)
}

#[test]
fn a_list_of_checked_texts() {
    let second = [b"x".to_vec(), b"b".to_vec(), b"x".to_vec()];
    assert_eq!(differing(&["a", "b", "a"], &second).unwrap(), ["b/3", "x/3"]);
    assert!(differing(&[], &[vec![0xff]]).is_err());
}

/// A name that Blood has as well.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Ordering {
    First,
    Last,
}

fn turned(x: Ordering) -> Ordering {
    match x {
        Ordering::First => Ordering::Last,
        Ordering::Last => Ordering::First,
    }
}

#[test]
fn a_type_with_a_name_of_the_standard_library() {
    assert_eq!(turned(Ordering::First), Ordering::Last);
    assert_eq!(turned(Ordering::Last), Ordering::First);
    assert_eq!(3.cmp(&2), std::cmp::Ordering::Greater);
}

type Slot<'a> = Option<(&'a str, (u64, u64))>;

fn moved(slots: &mut [Slot<'_>], at: usize, to: u64) {
    if let Some((_, (from, _))) = &mut slots[at] {
        *from = to;
    }
}

#[test]
fn a_number_beside_a_view_in_an_item() {
    let mut slots = vec![Some(("a", (1, 2))), None, Some(("b", (3, 4)))];
    moved(&mut slots, 0, 9);
    moved(&mut slots, 1, 9);
    assert_eq!(slots, [Some(("a", (9, 2))), None, Some(("b", (3, 4)))]);
}

/// The names that a list of rows gives to others.
fn renames<'a>(rows: &'a [[String; 3]]) -> BTreeMap<&'a str, (&'a str, usize)> {
    let mut names = BTreeMap::new();
    for (i, [from, to, note]) in rows.iter().enumerate() {
        names.insert(from.as_str(), (to.as_str(), i + note.len()));
    }
    names
}

#[test]
fn texts_of_arrays_in_a_list() {
    let row = |a: &str, b: &str, c: &str| [a.to_string(), b.to_string(), c.to_string()];
    let rows = vec![row("a", "b", "--"), row("c", "d", ""), row("a", "e", "-")];
    let names = renames(&rows);
    assert_eq!(names["a"], ("e", 3));
    assert_eq!(names["c"], ("d", 1));
    assert_eq!(names.len(), 2);
}

struct Table<'a> {
    starts: Vec<usize>,
    names: Vec<Option<&'a str>>,
}

impl<'a> Table<'a> {
    fn row(&self, i: usize) -> Option<&[Option<&'a str>]> {
        (i + 1 < self.starts.len()).then(|| &self.names[self.starts[i]..self.starts[i + 1]])
    }
}

enum Names<'a> {
    Few(Vec<&'a str>),
    Many(Table<'a>),
}

impl<'a> Names<'a> {
    fn get(&self, kind: usize, at: usize) -> Option<&'a str> {
        match self {
            Names::Few(names) => names.get(at).copied(),
            Names::Many(table) => {
                let row = table.row(kind)?;
                row.get(at).copied()?
            }
        }
    }
}

#[test]
fn a_part_of_what_an_arm_finds() {
    let many = Names::Many(Table { starts: vec![0, 1, 3], names: vec![Some("a"), None, Some("c")] });
    assert_eq!((many.get(0, 0), many.get(1, 0), many.get(1, 1)), (Some("a"), None, Some("c")));
    assert_eq!((many.get(0, 1), many.get(2, 0)), (None, None));
    let few = Names::Few(vec!["x"]);
    assert_eq!((few.get(5, 0), few.get(0, 1)), (Some("x"), None));
}

struct Losers {
    #[allow(clippy::box_collection)]
    rows: Option<Box<Vec<usize>>>,
}

impl Losers {
    fn has(&self, x: usize) -> bool {
        self.rows.as_ref().is_some_and(|rows| rows.binary_search(&x).is_ok())
    }
}

#[test]
fn a_list_in_a_box() {
    let some = Losers { rows: Some(Box::new(vec![1, 4, 9])) };
    assert!(some.has(4) && !some.has(5));
    assert!(!Losers { rows: None }.has(4));
}

fn sizes(x: u32) -> (u32, Option<u32>, Vec<i32>) {
    (x.ilog2(), x.checked_ilog2(), (-1..=2).rev().collect())
}

#[test]
fn logarithms_and_ranges() {
    assert_eq!(sizes(1), (0, Some(0), vec![2, 1, 0, -1]));
    assert_eq!(sizes(1025).0, 10);
    assert_eq!((0u32.checked_ilog2(), u32::MAX.ilog2(), 256u64.ilog2()), (None, 31, 8));
}

/// A part of a header, which holds a copy of its bytes in Blood.
#[derive(Clone, Copy)]
struct Header<'a> {
    bytes: &'a [u8; 2],
}

fn named<'a>(names: &'a [u8], header: Header<'a>) -> Option<&'a [u8]> {
    let rest = names.get(usize::from(header.bytes[0])..)?;
    rest.get(..usize::from(header.bytes[1]))
}

fn all_named<'a>(names: &'a [u8], headers: &'a [[u8; 2]]) -> Vec<Option<&'a [u8]>> {
    let mut all: Vec<Option<&[u8]>> = Vec::new();
    for (i, header) in headers.iter().map(|bytes| Header { bytes }).enumerate() {
        if let Some(name) = named(names, header) {
            all.resize(headers.len(), None);
            all[i] = Some(name);
        }
    }
    all
}

#[test]
fn a_header_made_in_each_turn() {
    let all = all_named(b"abcd", &[[0, 2], [9, 1], [3, 1]]);
    assert_eq!(all, [Some(&b"ab"[..]), None, Some(&b"d"[..])]);
    assert!(all_named(b"", &[[1, 0]]).is_empty());
}

fn blob(bytes: &[u8]) -> &[u8] {
    let mut found = &[][..];
    if let Some(rest) = bytes.strip_prefix(b"x") {
        found = rest;
    }
    found
}

#[test]
fn a_slice_of_nothing() {
    assert_eq!(blob(b"xyz"), b"yz");
    assert_eq!(blob(b"yz"), b"");
}

fn identity(x: u128) -> (std::num::NonZeroU128, bool) {
    let x = std::num::NonZeroU128::new(x);
    (x.unwrap_or(std::num::NonZeroU128::MIN), x.is_some())
}

#[test]
fn wide_numbers_that_are_not_zero() {
    let wide = identity(1 << 100);
    assert_eq!((wide.0.get(), wide.1), (1 << 100, true));
    assert_eq!((identity(0).0.get(), identity(0).1), (1, false));
}

fn noted(log: &mut Vec<u32>, x: u32) -> u32 {
    log.push(x);
    x
}

fn small(log: &mut Vec<u32>, x: u32) -> Option<u32> {
    (noted(log, x) < 5).then_some(x)
}

#[test]
fn the_second_value_is_made_second() {
    let mut log = Vec::new();
    let a = small(&mut log, 6).unwrap_or(noted(&mut log, 7));
    let b = small(&mut log, 1).map_or(noted(&mut log, 8), |x| x + 1);
    let c = small(&mut log, 9).or(small(&mut log, 2));
    let d = small(&mut log, 3).ok_or(noted(&mut log, 10));
    let e = small(&mut log, 4).zip(small(&mut log, 11));
    assert_eq!((a, b, c, d, e), (7, 2, Some(2), Ok(3), None));
    assert_eq!(log, [6, 7, 1, 8, 9, 2, 3, 10, 4, 11]);
}

fn length(bytes: &[u8]) -> Result<usize, &'static str> {
    if bytes.len() > 3 { Err("long") } else { Ok(bytes.len()) }
}

fn plain(bytes: &[u8]) -> Result<Option<Vec<u8>>, &'static str> {
    let length = length(bytes)?;
    match bytes.first() {
        None => Err("nothing"),
        Some(b'*') => Ok(Some(vec![length as u8])),
        Some(_) => Ok(None),
    }
}

fn parsed(bytes: Vec<u8>) -> Result<Vec<u8>, &'static str> {
    Ok(plain(&bytes)?.unwrap_or(bytes))
}

#[test]
fn a_fixed_error_about_an_own_value() {
    assert_eq!(parsed(b"ab".to_vec()), Ok(b"ab".to_vec()));
    assert_eq!(parsed(b"*a".to_vec()), Ok(vec![2]));
    assert_eq!((parsed(vec![]), parsed(vec![1; 4])), (Err("nothing"), Err("long")));
}

fn marks(kind: u8) -> &'static [(u64, &'static [u8])] {
    match kind {
        0 => &[(0, b"$t")],
        1 => &[(0, b"$t"), (4, b"$aa")],
        _ => &[],
    }
}

fn member(kind: u8) -> (u16, &'static [u8]) {
    let name: &[u8] = match kind {
        0 => b".bss",
        _ => b".idata$2",
    };
    (u16::from(kind), name)
}

#[test]
fn constant_lists_that_are_lent() {
    let sizes: Vec<_> = (0..3).map(|kind| marks(kind).iter().map(|m| m.1.len()).sum::<usize>()).collect();
    assert_eq!(sizes, [2, 5, 0]);
    assert_eq!((member(0), member(3)), ((0, &b".bss"[..]), (3, &b".idata$2"[..])));
}

fn by_name(rows: &[(u64, String)], from: u64) -> (Vec<(u64, &str)>, Option<&str>) {
    let mut late: Vec<(u64, &str)> = rows.iter().map(|(i, n)| (*i, n.as_ref())).filter(|&(i, _)| i >= from).collect();
    late.sort_unstable_by_key(|&(i, _)| i);
    (late, rows.iter().find_map(|(i, n)| (*i < from).then_some(n.as_str())))
}

#[test]
fn parts_of_items_that_are_kept() {
    let rows = vec![(3, "c".to_string()), (1, "a".to_string()), (2, "b".to_string())];
    assert_eq!(by_name(&rows, 2), (vec![(2, "b"), (3, "c")], Some("a")));
    assert_eq!(by_name(&rows, 0).1, None);
}

struct Part {
    name: [u8; 4],
    data: Vec<u8>,
}

struct Whole {
    parts: Box<[Part]>,
}

impl Whole {
    fn parts(&self) -> &[Part] {
        &self.parts
    }

    fn name(&self, i: usize) -> &[u8] {
        let name = &self.parts()[i].name;
        if name[0] == b'/' { &self.parts()[i].data } else { &name[..2] }
    }
}

#[test]
fn a_part_of_an_array_in_a_list() {
    let part = |name: &[u8; 4]| Part { name: *name, data: vec![1, 2, 3] };
    let whole = Whole { parts: vec![part(b"abcd"), part(b"/abc")].into() };
    assert_eq!((whole.name(0), whole.name(1)), (&b"ab"[..], &[1, 2, 3][..]));
}

pub struct Walk<'a> {
    list: &'a [&'a str],
    at: usize,
}

impl<'a> Walk<'a> {
    fn next(&mut self) -> Option<(&'a str, &'a [&'a str])> {
        let word = *self.list.get(self.at)?;
        self.at += 1;
        Some((word, &self.list[self.at..]))
    }
}

fn joined(first: u32, pair: (&str, &[&str])) -> Option<usize> {
    (pair.0.len() > 1).then_some(first as usize + pair.1.len())
}

fn taken(log: &mut Vec<usize>, x: usize) -> usize {
    log.push(x);
    x
}

fn both(list: &[&str], log: &mut Vec<usize>, at: usize) -> Option<usize> {
    joined(1, Walk { list, at: taken(log, at) }.next()?)
}

#[test]
fn a_lent_value_is_made_once() {
    let mut log = Vec::new();
    assert_eq!(both(&["ab", "c", "d"], &mut log, 0), Some(3));
    assert_eq!(both(&["ab", "c"], &mut log, 1), None);
    assert_eq!(both(&["ab", "c"], &mut log, 5), None);
    assert_eq!(log, [0, 1, 5]);
}

fn rest<'a>(list: &'a [&'a str], log: &mut Vec<usize>, at: usize) -> Option<&'a [&'a str]> {
    let pair = Walk { list, at: taken(log, at) }.next()?;
    (!pair.0.is_empty()).then_some(pair.1)
}

#[test]
fn a_lent_value_whose_views_leave_is_made_once() {
    let mut log = Vec::new();
    assert_eq!(rest(&["ab", "c", "d"], &mut log, 0), Some(&["c", "d"][..]));
    assert_eq!(rest(&["", "c"], &mut log, 0), None);
    assert_eq!(rest(&["ab"], &mut log, 7), None);
    assert_eq!(log, [0, 0, 7]);
}

struct Picture<'a> {
    base: &'a [u8],
    pages: Vec<Vec<u8>>,
}

struct Shelf {
    names: Vec<Vec<u8>>,
}

fn widen(picture: &mut Picture<'_>, len: usize) {
    picture.pages.push(vec![0; len]);
}

fn reserve(rows: &mut Shelf, picture: &mut Picture<'_>) -> Result<(), String> {
    if picture.base.is_empty() {
        return Err("nothing".to_owned());
    }
    rows.names.push(picture.base.to_vec());
    widen(picture, 1);
    Ok(())
}

fn placed(rows: &mut Shelf, picture: &mut Picture<'_>, len: usize) -> Result<usize, String> {
    reserve(rows, picture)?;
    if rows.names.len() < 3 {
        widen(picture, len);
    }
    rows.names[0].push(7);
    Ok(rows.names.len())
}

#[test]
fn a_list_beside_a_struct_with_views() {
    let mut rows = Shelf { names: Vec::new() };
    let mut picture = Picture { base: b"ab", pages: Vec::new() };
    let mut sum = 0;
    for len in [2, 5, 9] {
        sum += placed(&mut rows, &mut picture, len).unwrap();
    }
    assert_eq!((sum, rows.names), (6, vec![b"ab\x07\x07\x07".to_vec(), b"ab".to_vec(), b"ab".to_vec()]));
    assert_eq!(picture.pages.iter().map(Vec::len).collect::<Vec<_>>(), [1, 2, 1, 5, 1]);
    let mut empty = Picture { base: b"", pages: Vec::new() };
    assert_eq!(placed(&mut Shelf { names: Vec::new() }, &mut empty, 1), Err("nothing".to_owned()));
}

fn words(level: &str) -> usize {
    ["-z", &format!("report={level}"), "-o"].iter().map(|word| word.len()).sum()
}

#[test]
fn a_made_text_in_a_list() {
    assert_eq!((words(""), words("none")), (11, 15));
}

struct Slots(Vec<std::sync::atomic::AtomicU64>);

struct Shared {
    slots: Option<Slots>,
    more: u64,
}

impl Slots {
    fn find(&self, is: impl Fn(u64) -> bool) -> Option<usize> {
        self.0.iter().position(|slot| is(slot.load(std::sync::atomic::Ordering::Relaxed)))
    }
}

impl Shared {
    fn at(&self, x: u64) -> Option<usize> {
        let at = self.slots.as_ref()?.find(|slot| slot == x + self.more)?;
        Some(at + 1)
    }

    fn slots(&self) -> &Slots {
        self.slots.as_ref().unwrap()
    }
}

fn raise(slots: &Slots, at: usize) -> u64 {
    slots.0[at].fetch_add(5, std::sync::atomic::Ordering::Relaxed)
}

#[test]
fn a_struct_of_atomics_in_an_option() {
    let slots = Slots([3, 4, 9].into_iter().map(std::sync::atomic::AtomicU64::new).collect());
    let shared = Shared { slots: Some(slots), more: 1 };
    assert_eq!((shared.at(2), shared.at(8), shared.at(5)), (Some(1), Some(3), None));
    assert_eq!(raise(shared.slots(), 1), 4);
    assert_eq!((shared.at(8), Shared { slots: None, more: 0 }.at(3)), (Some(2), None));
}

struct Labels<'a> {
    owners: std::collections::HashMap<u32, Vec<usize>>,
    ends: &'a [u64],
}

impl Labels<'_> {
    fn take(&mut self, key: u32, end: u64) -> Option<usize> {
        let owners = self.owners.get_mut(&key)?;
        let at = owners.iter().position(|&owner| self.ends.get(owner).is_some_and(|&e| e >= end))?;
        Some(owners.swap_remove(at))
    }
}

#[test]
fn a_list_in_a_map_beside_another_field() {
    let mut labels = Labels { owners: [(7, vec![0, 1, 2, 9])].into(), ends: &[5, 8, 8] };
    let taken = [labels.take(7, 6), labels.take(7, 6), labels.take(7, 6), labels.take(8, 0), labels.take(7, 1)];
    assert_eq!(taken, [Some(1), Some(2), None, None, Some(0)]);
    assert_eq!(labels.owners[&7], [9]);
}

fn starts(runs: &[(u64, u64)], bounds: &[u64], skip: &dyn Fn(u64) -> bool) -> Vec<u64> {
    let mut found = Vec::new();
    for &(start, len) in runs {
        if skip(start) {
            continue;
        }
        for at in 0..len {
            let from = start * 10 + at;
            let first = bounds.partition_point(|&bound| bound < from);
            found.extend(bounds[first..].iter().take_while(|&&bound| bound <= from + 1));
        }
        if len > 1 {
            let last = start + len;
            found.push(bounds.partition_point(|&bound| bound <= last) as u64);
        }
    }
    found
}

#[test]
fn a_search_beside_a_given_closure() {
    let bounds = [1, 10, 11, 20, 21, 30];
    assert_eq!(starts(&[(1, 2), (2, 1), (3, 1)], &bounds, &|start| start == 2), [10, 11, 11, 1, 30]);
    assert_eq!(starts(&[(0, 1)], &bounds, &|_| false), [1]);
}

#[derive(Clone, Copy)]
struct EntryAt {
    at: usize,
    len: usize,
}

struct NamesAt<'a> {
    text: &'a [u8],
    entries: Vec<EntryAt>,
}

impl<'a> NamesAt<'a> {
    fn at(&self, i: usize) -> EntryAt {
        self.entries[i]
    }

    fn name(&self, entry: &EntryAt) -> &'a [u8] {
        &self.text[entry.at..][..entry.len]
    }
}

fn long<'a>(names: &NamesAt<'a>, keys: &[u32]) -> Option<&'a [u8]> {
    (0..names.entries.len()).map(|i| names.at(i)).zip(keys).find_map(|(entry, &key)| {
        let rest = entry.len.checked_sub(2)?;
        (rest > 0 && key != 0).then(|| names.name(&entry))
    })
}

#[test]
fn a_name_by_a_copied_entry() {
    let entries = [(0, 1), (0, 3), (1, 4)].map(|(at, len)| EntryAt { at, len }).to_vec();
    let names = NamesAt { text: b"abcdef", entries };
    assert_eq!((long(&names, &[1, 1, 1]), long(&names, &[1, 0, 1])), (Some(&b"abc"[..]), Some(&b"bcde"[..])));
    assert_eq!(long(&names, &[1, 0]), None);
}

#[derive(Clone, PartialEq, Debug)]
struct Region {
    name: Vec<u8>,
    size: u64,
}

fn include(all: &mut Vec<Region>, more: &[Region]) {
    for region in more {
        if !all.iter().any(|known| known.name == region.name) {
            all.push(region.clone());
        }
    }
}

#[test]
fn a_copy_of_an_item_in_a_list() {
    let region = |name: &[u8], size| Region { name: name.to_vec(), size };
    let mut all = vec![region(b"a", 1)];
    include(&mut all, &[region(b"a", 2), region(b"b", 3), region(b"b", 4)]);
    assert_eq!(all, [region(b"a", 1), region(b"b", 3)]);
}

struct Gone {
    rows: Option<Box<[u32]>>,
    names: Vec<u8>,
}

fn lost(list: &[Gone]) -> Vec<u8> {
    let mut found = Vec::new();
    for one in list {
        found.extend(one.rows.iter().flat_map(|rows| rows.iter()).map(|&row| one.names[row as usize]));
    }
    found
}

#[test]
fn a_boxed_list_in_an_option() {
    let one = |rows: Option<&[u32]>| Gone { rows: rows.map(Into::into), names: b"xyz".to_vec() };
    assert_eq!(lost(&[one(Some(&[2, 0])), one(None), one(Some(&[1]))]), b"zxy");
}

enum Miss {
    Bytes { at: u32 },
    File,
    Count,
}

impl std::fmt::Display for Miss {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::File => "a file",
            Self::Count => "a count",
            Self::Bytes { .. } => unreachable!(),
        })
    }
}

#[test]
fn a_text_from_arms_of_which_one_panics() {
    assert_eq!(format!("{} and {}", Miss::File, Miss::Count), "a file and a count");
    let at = match (Miss::Bytes { at: 3 }) {
        Miss::Bytes { at } => at,
        _ => 0,
    };
    assert_eq!(at, 3);
}

enum Term {
    Name(Vec<u8>),
    Sum(Box<Term>, Box<Term>),
    Number(u64),
}

impl Term {
    fn names<'a>(&'a self, out: &mut Vec<&'a [u8]>) {
        match self {
            Self::Name(name) => out.push(name),
            Self::Sum(a, b) => {
                a.names(out);
                b.names(out);
            }
            Self::Number(_) => {}
        }
    }
}

struct Set {
    term: Term,
    size: u64,
}

enum Order {
    Set(Set),
    Check(Term, u8),
    Group(Box<Group>),
    Nothing,
}

struct Group {
    at: Option<Term>,
    body: Vec<Order>,
}

fn group_names<'a>(group: &'a Group, out: &mut Vec<&'a [u8]>) {
    for term in group.at.iter() {
        term.names(out);
    }
}

fn all_names(orders: &[Order]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    for order in orders {
        match order {
            Order::Set(set) if set.size == 0 => {}
            Order::Set(set) => set.term.names(&mut out),
            Order::Check(term, _) => term.names(&mut out),
            Order::Group(group) => {
                group_names(group, &mut out);
                for inner in &group.body {
                    match inner {
                        Order::Set(set) => set.term.names(&mut out),
                        Order::Check(..) | Order::Group(_) | Order::Nothing => {}
                    }
                }
            }
            Order::Nothing => {}
        }
    }
    out
}

#[test]
fn names_in_the_parts_of_an_enum() {
    let name = |name: &[u8]| Term::Name(name.to_vec());
    let sum = Term::Sum(Box::new(name(b"a")), Box::new(Term::Sum(Box::new(Term::Number(3)), Box::new(name(b"bc")))));
    let body = vec![Order::Set(Set { term: name(b"in"), size: 0 }), Order::Check(name(b"out"), 1), Order::Nothing];
    let orders = [
        Order::Set(Set { term: sum, size: 1 }),
        Order::Nothing,
        Order::Set(Set { term: name(b"no"), size: 0 }),
        Order::Check(name(b"d"), 2),
        Order::Group(Box::new(Group { at: Some(name(b"at")), body })),
        Order::Group(Box::new(Group { at: None, body: Vec::new() })),
    ];
    assert_eq!(all_names(&orders), [&b"a"[..], b"bc", b"d", b"at", b"in"]);
}

struct Label(Vec<u8>);

impl std::ops::Deref for Label {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

struct Frame {
    label: Option<Label>,
    rows: Vec<Vec<u64>>,
    pair: Vec<Option<(&'static str, Tail)>>,
}

struct Tail(u8);

enum Held {
    Path(std::path::PathBuf),
    Label(Label),
    Frame(Box<Frame>),
    Empty,
}

enum Row<'a> {
    Listed(&'a [u64]),
    #[allow(dead_code)]
    Missing,
}

impl Held {
    fn path(&self) -> Option<&std::path::Path> {
        match self {
            Held::Path(path) => Some(path),
            _ => None,
        }
    }

    fn bytes(&self) -> &[u8] {
        match self {
            Held::Label(label) => label,
            Held::Frame(frame) => frame.label.as_deref().unwrap_or(b"none"),
            Held::Path(_) | Held::Empty => b"",
        }
    }
}

fn frame_at(held: &[Held], at: Option<usize>, first: bool) -> Option<&Frame> {
    match at.and_then(|at| held.get(at)) {
        Some(Held::Frame(frame)) => Some(frame),
        _ if first && !held.is_empty() => held.iter().find_map(|h| match h {
            Held::Frame(frame) => Some(&**frame),
            _ => None,
        }),
        _ => None,
    }
}

impl Frame {
    fn row(&self, at: usize) -> Option<Row<'_>> {
        Some(Row::Listed(self.rows.get(at)?))
    }

    fn tail(&self, at: u32) -> Option<&Tail> {
        self.pair[at as usize].as_ref().map(|(_, tail)| tail)
    }
}

fn rows_in(held: &[Held]) -> usize {
    let mut count = 0;
    for h in held {
        let rows: &[Vec<u64>] = match h {
            Held::Frame(frame) => &frame.rows,
            _ => &[],
        };
        count += rows.len();
    }
    count
}

fn label_size(frame: &Frame) -> (usize, bool) {
    let of = frame;
    let label = of.label.as_ref();
    match (of.rows.is_empty(), label) {
        (true, _) => (0, false),
        (false, None) => (1, false),
        (false, Some(label)) => (label.0.len(), true),
    }
}

fn total(row: &[u64; 2]) -> u64 {
    row.iter().sum()
}

#[test]
fn what_an_arm_lends_leaves_the_function() {
    let frame = |label: Option<&[u8]>| Frame {
        label: label.map(|l| Label(l.to_vec())),
        rows: vec![vec![1, 2], vec![3]],
        pair: vec![None, Some(("x", Tail(7)))],
    };
    let held = [
        Held::Path("a/b".into()),
        Held::Frame(Box::new(frame(Some(b"abc")))),
        Held::Label(Label(b"l".to_vec())),
        Held::Empty,
        Held::Frame(Box::new(frame(None))),
    ];
    assert_eq!(held[0].path(), Some(std::path::Path::new("a/b")));
    assert!(held[1].path().is_none());
    let bytes: Vec<_> = held.iter().map(|h| h.bytes()).collect();
    assert_eq!(bytes, [&b""[..], b"abc", b"l", b"", b"none"]);
    let last = frame_at(&held, Some(4), false);
    assert!(last.is_some_and(|f| f.bytes_of_label().is_none()));
    let first = frame_at(&held, Some(0), true);
    assert!(first.is_some_and(|f| f.bytes_of_label() == Some(b"abc")));
    assert!(frame_at(&held, Some(0), false).is_none());
    assert!(frame_at(&held, None, false).is_none());
    let frame = frame(None);
    assert!(matches!(frame.row(1), Some(Row::Listed([3]))));
    assert!(frame.row(2).is_none());
    assert!(frame.tail(0).is_none());
    assert_eq!(frame.tail(1).unwrap().0, 7);
    assert_eq!(rows_in(&held), 4);
    assert_eq!(label_size(&frame), (1, false));
    let rows = [[1u64, 2], [3, 4]];
    let second = &rows[1];
    assert_eq!(total(second), 7);
}

struct HeldShelf {
    held: Vec<Held>,
}

struct HeldStore {
    shelf: HeldShelf,
}

impl HeldStore {
    fn shelf(&self) -> &HeldShelf {
        &self.shelf
    }
}

fn row_at(store: &HeldStore, at: usize, row: usize) -> Option<(&Vec<u64>, Option<&Frame>)> {
    match &store.shelf().held[at] {
        Held::Frame(frame) => Some((&frame.rows[row], (row > 0).then_some(frame))),
        _ => None,
    }
}

#[test]
fn an_item_of_a_field_of_what_a_call_gives() {
    let frame = Frame { label: None, rows: vec![vec![1, 2], vec![3]], pair: Vec::new() };
    let store = HeldStore { shelf: HeldShelf { held: vec![Held::Empty, Held::Frame(Box::new(frame))] } };
    assert!(row_at(&store, 0, 0).is_none());
    let first = row_at(&store, 1, 0);
    assert!(first.is_some_and(|(row, frame)| row.len() == 2 && frame.is_none()));
    let second = row_at(&store, 1, 1);
    assert!(second.is_some_and(|(row, frame)| row[0] == 3 && frame.is_some_and(|f| f.rows.len() == 2)));
}

impl Frame {
    fn bytes_of_label(&self) -> Option<&[u8]> {
        self.label.as_deref()
    }
}

struct Source<'a> {
    name: &'a str,
    of: &'a Store2,
}

struct Store2 {
    size: u64,
}

struct Claim<'a> {
    source: Source<'a>,
    by: &'a [u64],
    tried: u64,
    own: Option<&'a str>,
}

impl Store2 {
    fn source<'a>(&'a self, name: &'a str) -> Source<'a> {
        Source { name, of: self }
    }
}

impl<'a> Claim<'a> {
    fn new(by: &'a [u64], source: Source<'a>) -> Self {
        Self { source, by, tried: 0, own: None }
    }
}

struct Object {
    name: &'static str,
    store: Store2,
}

fn claim<'a>(by: Option<&'a [u64]>, object: &'a Object) -> Option<Claim<'a>> {
    by.map(|by| Claim::new(by, object.store.source(object.name)))
}

/// The first place of each name, and how often one came again.
fn firsts<'a>(ids: &[u32], parsed: Vec<(Vec<u8>, Vec<&'a str>)>) -> Option<(Vec<(u32, u8)>, usize)> {
    let mut known = std::collections::HashMap::<&'a str, u32>::new();
    let (mut found, mut again) = (Vec::new(), 0);
    for (&id, (kinds, names)) in ids.iter().zip(parsed) {
        let mut names = names.into_iter();
        for kind in kinds {
            if kind == 0 {
                continue;
            }
            let name = names.next()?;
            if known.contains_key(name) {
                again += 1;
            } else {
                known.insert(name, id);
                found.push((id, kind));
            }
        }
    }
    Some((found, again))
}

#[test]
fn structs_of_references_and_lists_of_them_in_turn() {
    let object = Object { name: "o", store: Store2 { size: 9 } };
    let by = [4, 5];
    assert!(claim(None, &object).is_none());
    let found = claim(Some(&by), &object);
    assert!(found.is_some_and(|c| {
        c.source.name == "o" && c.source.of.size == 9 && c.by.len() == 2 && c.tried == 0 && c.own.is_none()
    }));
    let lists = || vec![(vec![1, 0, 2], vec!["a", "b"]), (vec![3, 4], vec!["b", "c"]), (vec![5], vec!["d"])];
    assert_eq!(firsts(&[7, 8], lists()), Some((vec![(7, 1), (7, 2), (8, 4)], 1)));
    assert_eq!(firsts(&[7, 8, 9, 10], lists()), Some((vec![(7, 1), (7, 2), (8, 4), (9, 5)], 1)));
    assert_eq!(firsts(&[1], vec![(vec![1, 1], vec!["a"])]), None);
}

struct NameSlots {
    seed: u64,
    list: Vec<u32>,
}

impl NameSlots {
    fn find(&self, hash: u64, mut same: impl FnMut(usize) -> bool) -> Option<u32> {
        let at = (hash ^ self.seed) as usize;
        self.list.get(at).copied().filter(|_| same(at))
    }
}

struct NamedSlots {
    slots: Option<NameSlots>,
    sizes: Vec<u8>,
}

impl NamedSlots {
    fn find(&self, name: &[u8]) -> Option<u32> {
        if name.is_empty() {
            return None;
        }
        let id = self.slots.as_ref()?.find(name.len() as u64, |at| at < 3 && self.sizes[at] > 0)?;
        Some(id + 1)
    }
}

#[test]
fn a_part_that_is_there_is_asked() {
    let named = NamedSlots { slots: Some(NameSlots { seed: 1, list: vec![5, 6, 7] }), sizes: vec![1, 1, 1] };
    assert_eq!(named.find(b"a"), Some(6));
    assert_eq!(named.find(b"abc"), Some(8));
    assert_eq!(named.find(b"abcdef"), None);
    assert_eq!(named.find(b""), None);
    assert_eq!(NamedSlots { slots: None, sizes: Vec::new() }.find(b"a"), None);
}
