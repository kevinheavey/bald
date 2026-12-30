//! Small parts of `std`, and a static whose value a function gives.
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Fate {
    Lost,
    Collected,
}

#[derive(Clone, Copy, Debug, PartialEq)]
struct Placement {
    out: u32,
    fate: Fate,
    key: (u16, bool),
}

const fn left_out(fate: Fate) -> Placement {
    Placement { out: u32::MAX - 1, fate, key: (7, true) }
}

static LOST: Placement = left_out(Fate::Lost);
static COLLECTED: Placement = left_out(Fate::Collected);

fn placement(collected: bool) -> &'static Placement {
    if collected { &COLLECTED } else { &LOST }
}

#[test]
fn computed_statics() {
    assert_ne!(LOST, COLLECTED);
    let found = placement(true);
    assert_eq!(
        (found.out, found.fate, found.key.0, placement(false).fate),
        (u32::MAX - 1, Fate::Collected, 7, Fate::Lost)
    );
}

fn turned(names: &[&str], by: usize, left: bool) -> Vec<String> {
    let mut names: Vec<String> = names.iter().map(|n| n.to_string()).collect();
    if left {
        names.rotate_left(by)
    } else {
        names[1..].rotate_right(by)
    }
    names
}

#[test]
fn rotated() {
    let names = ["a", "b", "c", "d"];
    assert_eq!(turned(&names, 1, true), ["b", "c", "d", "a"]);
    assert_eq!(turned(&names, 4, true), names);
    assert_eq!(turned(&names, 0, true), names);
    assert_eq!(turned(&names, 2, false), ["a", "c", "d", "b"]);
    let mut bytes = [1u8, 2, 3, 4, 5];
    bytes[1..].rotate_left(3);
    assert_eq!(bytes, [1, 5, 2, 3, 4]);
}

#[test]
#[should_panic]
fn rotated_too_far() {
    turned(&["a", "b"], 3, true);
}

fn extended(path: &str, with: &str) -> (bool, String) {
    let mut path = PathBuf::from(path);
    let added = path.add_extension(with);
    (added, path.to_str().unwrap().to_owned())
}

#[test]
fn extensions() {
    for (path, with, added, whole) in [
        ("a/b.txt", "gz", true, "a/b.txt.gz"),
        ("a/b", format!("{}.{}", "c2idx", 4).as_str(), true, "a/b.c2idx.4"),
        ("a/b//", "x", true, "a/b.x"),
        ("a/b/.", "x", true, "a/b.x"),
        ("a/b/", "", true, "a/b/"),
        ("a/..", "x", false, "a/.."),
        ("/", "x", false, "/"),
        ("", "x", false, ""),
    ] {
        assert_eq!(extended(path, with), (added, whole.to_owned()));
    }
}

#[test]
#[should_panic]
fn extension_with_a_separator() {
    extended("a", "b/c");
}

#[test]
fn wide_ranges() {
    let keys: Vec<(u128, u8)> = (0u128..5).map(|n| ((3 << 64) | n, n as u8)).collect();
    assert_eq!((keys.len(), keys[4]), (5, ((3 << 64) + 4, 4)));
    let mut sum = 0;
    for n in 2..6u128 {
        sum += n << 80;
    }
    assert_eq!(sum, 14 << 80);
    let last: Vec<u128> = (0..4).rev().step_by(2).filter(|n: &u128| *n > 0).collect();
    assert_eq!(last, [3, 1]);
}

/// Rows of two widths, and going over them.
#[derive(Clone, Copy)]
enum Slice<'a> {
    Compact(&'a [u8]),
    Wide(&'a [[u32; 2]]),
}

struct Iter<'a>(Slice<'a>);

impl Iterator for Iter<'_> {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        match &mut self.0 {
            Slice::Compact(v) => {
                let (r, rest) = v.split_first()?;
                *v = rest;
                Some(u32::from(*r))
            }
            Slice::Wide(v) => {
                let (r, rest) = v.split_first()?;
                *v = rest;
                Some(r[0] + r[1])
            }
        }
    }
}

impl<'a> IntoIterator for Slice<'a> {
    type Item = u32;
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        Iter(self)
    }
}

/// Pass over one, and give the next.
fn second(rows: &mut Iter<'_>) -> Option<u32> {
    rows.next()?;
    rows.next()
}

#[test]
fn rows_of_two_widths() {
    let wide = [[1, 2], [3, 4], [5, 6]];
    let mut seen = Vec::new();
    for rows in [Slice::Compact(&[7, 8, 9, 10]), Slice::Wide(&wide), Slice::Compact(&[])] {
        for row in rows {
            seen.push(row);
        }
        seen.push(rows.into_iter().map(|r| r * 2).sum());
        let mut rows = Iter(rows);
        seen.push(second(&mut rows).unwrap_or(1000));
        seen.push(rows.next().unwrap_or(2000));
    }
    assert_eq!(seen, [7, 8, 9, 10, 68, 8, 9, 3, 7, 11, 42, 7, 11, 0, 1000, 2000]);
}

/// Numbers in order, with how many there are of each parity.
#[derive(Debug, PartialEq)]
struct Sorted {
    numbers: Vec<u32>,
    odd: usize,
}

impl FromIterator<u32> for Sorted {
    fn from_iter<I: IntoIterator<Item = u32>>(numbers: I) -> Self {
        let mut numbers = numbers.into_iter().collect::<Vec<_>>();
        numbers.sort_unstable();
        let odd = numbers.iter().filter(|n| *n % 2 == 1).count();
        Sorted { numbers, odd }
    }
}

#[test]
fn own_collection() {
    let sorted: Sorted = [5, 2, 9].into_iter().map(|n| n + 1).collect();
    assert_eq!(sorted, Sorted { numbers: vec![3, 6, 10], odd: 1 });
    assert_eq!((0..0).collect::<Sorted>().numbers.len(), 0);
}

fn widened(from: &Vec<u8>) -> Vec<u16> {
    let mut wide = Vec::with_capacity(from.capacity().max(from.len() + 1));
    wide.extend(from.iter().map(|&b| u16::from(b)));
    wide.push(256);
    wide
}

#[test]
fn room() {
    assert_eq!(widened(&vec![1, 2]), [1, 2, 256]);
    let rows = vec![vec![1u32], vec![], vec![0, 2]];
    assert_eq!(rows.as_slice(), &[vec![1], vec![], vec![0, 2]]);
}

#[derive(Debug, PartialEq)]
enum Store {
    Narrow(Vec<u8>),
    Wide(Vec<u32>),
}

struct Rows(Store);

impl Rows {
    fn push(&mut self, n: u32) {
        match &mut self.0 {
            Store::Narrow(v) => {
                if let Ok(n) = u8::try_from(n) {
                    v.push(n);
                    return;
                }
                let mut wide = Vec::with_capacity(v.capacity().max(v.len() + 1));
                wide.extend(v.iter().map(|&b| u32::from(b)));
                wide.push(n);
                self.0 = Store::Wide(wide);
            }
            Store::Wide(v) => v.push(n),
        }
    }
}

#[test]
fn another_value_for_what_a_pattern_took() {
    let mut rows = Rows(Store::Narrow(vec![]));
    rows.push(1);
    assert_eq!(rows.0, Store::Narrow(vec![1]));
    rows.push(300);
    rows.push(2);
    assert_eq!(rows.0, Store::Wide(vec![1, 300, 2]));
}

struct Own<'a>(&'a [Placement]);

impl Own<'_> {
    fn get(&self, at: usize) -> Option<&Placement> {
        match self.0.get(at) {
            Some(placement) => Some(placement),
            None if at >= 5 => None,
            None => Some(if at == 4 { &COLLECTED } else { &LOST }),
        }
    }
}

#[test]
fn found_or_a_static() {
    let own = [Placement { out: 3, ..LOST }];
    let own = Own(&own);
    let mut outs = Vec::new();
    for at in [0, 3, 4] {
        let placement = own.get(at).expect("it is there");
        outs.push((placement.out & 7, placement.fate));
    }
    assert_eq!(outs, [(3, Fate::Lost), (6, Fate::Lost), (6, Fate::Collected)]);
    assert!(own.get(5).is_none());
}

#[test]
fn a_new_list_lent_in_a_value() {
    let lists = [vec![1u32], vec![2]];
    assert_eq!((lists.len(), lists.get(1), lists.get(2)), (2, Some(&vec![2]), None));
}

type Tables<'b> = (&'b [[u8; 4]], &'b [[u8; 2]]);

fn tables(base: &[u8]) -> Option<Tables<'_>> {
    let (&count, rest) = base.split_first()?;
    let (rows, users) = rest.split_at_checked(usize::from(count) * 4)?;
    let (users, rest) = users.as_chunks::<2>();
    rest.is_empty().then_some((rows.as_chunks::<4>().0, users))
}

struct Records {
    base: Vec<u8>,
}

impl Records {
    fn rows(&self) -> &[[u8; 4]] {
        tables(&self.base).map_or(&[], |tables| tables.0)
    }

    fn sum(&self) -> Option<(usize, u32)> {
        let (rows, users) = tables(&self.base)?;
        let sum = users.iter().map(|user| u32::from(u16::from_le_bytes(*user))).sum();
        Some((rows.len(), sum))
    }

    fn used(&self) -> usize {
        let (rows, users) = tables(&self.base).unwrap_or_default();
        rows.len() * 10 + users.len()
    }
}

#[test]
fn groups_from_a_function() {
    let records = Records { base: vec![1, 5, 6, 7, 8, 1, 0, 2, 1] };
    assert_eq!(records.rows(), [[5, 6, 7, 8]]);
    assert_eq!((records.sum(), records.used()), (Some((1, 259)), 12));
    let odd = Records { base: vec![0, 5] };
    assert_eq!((odd.rows().len(), odd.sum(), odd.used()), (0, None, 0));
}

fn put(file: &mut [u8], at: usize, value: u32) -> bool {
    let Some(field) = file.get_mut(at..).and_then(<[u8]>::first_chunk_mut::<4>) else {
        return false;
    };
    let old = u32::from_le_bytes(*field);
    *field = (value + old).to_le_bytes();
    true
}

fn fill_slot(slot: &mut [u8], len: usize) {
    let Some((last, room)) = slot.get_mut(len.wrapping_sub(1)..).and_then(<[u8]>::split_last_mut) else {
        return;
    };
    room.fill(1);
    if let Some(first) = room.first_chunk_mut() {
        *first = [0x41, 0];
    }
    *last = 9;
}

#[test]
fn an_end_of_what_was_found() {
    let mut bytes = [0u8, 1, 2, 3, 4, 5, 6];
    assert!(put(&mut bytes, 1, 1) && !put(&mut bytes, 4, 1) && !put(&mut bytes, 9, 1));
    assert_eq!(bytes, [0, 2, 2, 3, 4, 5, 6]);
    fill_slot(&mut bytes, 3);
    assert_eq!(bytes, [0, 2, 0x41, 0, 1, 1, 9]);
    fill_slot(&mut bytes, 7);
    fill_slot(&mut bytes, 8);
    fill_slot(&mut bytes, 0);
    assert_eq!(bytes, [0, 2, 0x41, 0, 1, 1, 9]);
}

#[test]
fn orders() {
    let rows = [(1u8, 5u32), (0, 9), (1, 5), (1, 8)];
    let ascends = |of: &[(u8, u32)]| of.iter().filter(|row| row.0 == 1).is_sorted_by_key(|row| row.1);
    assert!(ascends(&rows) && !ascends(&[(1, 5), (0, 9), (1, 4)]) && ascends(&[]));
    let mut numbers = [1.5f64, -0.0, f64::NEG_INFINITY, 0.0, -2.0, f64::INFINITY, 1.25];
    numbers.sort_by(|a, b| b.total_cmp(a).then(std::cmp::Ordering::Equal));
    let bits: Vec<u64> = numbers.iter().map(|n| n.to_bits() >> 48).collect();
    assert_eq!(bits, [0x7ff0, 0x3ff8, 0x3ff4, 0, 0x8000, 0xc000, 0xfff0]);
    let mut key = [0u8; 32];
    key[..3].copy_from_slice(b"abc");
    key[31] = 7;
    let parts: (u128, u128) = (
        u128::from_be_bytes(key[..16].try_into().expect("16 bytes")),
        u128::from_be_bytes(key[16..].try_into().unwrap()),
    );
    assert_eq!((parts.0 >> 104, parts.1), (0x616263, 7));
    assert_eq!(parts.0.rem_euclid(10), parts.0 % 10);
}

use std::collections::{BTreeMap, BTreeSet};
const PAGE: usize = 4;
struct Image<'a> {
    base: &'a [u8],
    len: usize,
    pages: BTreeMap<usize, Vec<u8>>,
}
impl Image<'_> {
    fn page(&mut self, index: usize) -> &mut Vec<u8> {
        let (base, len) = (self.base, self.len);
        self.pages.entry(index).or_insert_with(|| {
            let start = index * PAGE;
            let end = (start + PAGE).min(base.len()).min(len);
            let mut page = Vec::with_capacity(PAGE);
            page.extend_from_slice(base.get(start..end).unwrap_or_default());
            page.resize(PAGE, 0);
            page
        })
    }
    fn write(&mut self, at: usize, part: &[u8]) {
        let within = at % PAGE;
        self.page(at / PAGE)[within..within + part.len()].copy_from_slice(part);
    }
    fn fill(&mut self, at: usize, len: usize, byte: u8) {
        self.page(at / PAGE)[at % PAGE..at % PAGE + len].fill(byte);
    }
}
#[test]
fn pages() {
    let mut image = Image { base: &[1, 2, 3, 4, 5, 6], len: 6, pages: BTreeMap::new() };
    image.write(5, &[9, 8]);
    image.fill(1, 2, 7);
    let all: Vec<u8> = image.pages.values().flatten().copied().collect();
    assert_eq!(all, [1, 7, 7, 4, 5, 9, 8, 0]);
}

#[derive(Default, Debug, PartialEq)]
struct Args {
    names: Vec<String>,
    base: bool,
}
fn switch(name: &str, args: &mut Args) {
    args.names.push(name.to_owned());
    args.base = !args.base;
}
#[test]
fn both() {
    let mut a = Args::default();
    let mut b = Args::default();
    for args in [&mut a, &mut b] {
        switch("one", args);
        switch("two", args);
        args.base = true;
    }
    assert_eq!(a, b);
    assert_eq!((a.names.len(), a.base), (2, true));
}
#[test]
fn numbered() {
    let (mut a, mut b, mut total) = (3u32, vec![1u8], 1usize);
    let mut c = 5;
    for (i, n) in [&mut a, &mut c].into_iter().enumerate() {
        *n += i as u32 * 10;
        if *n > 14 {
            *n -= 1;
        }
    }
    assert_eq!((a, c), (3, 14));
    let mut d = Vec::new();
    for (list, n) in [(&mut b, total), (&mut d, total + 1)] {
        for i in 0..n {
            if i == 1 {
                continue;
            }
            list.push(i as u8);
        }
        total += 5;
    }
    assert_eq!((b, d, total), (vec![1, 0], vec![0], 11));
}
#[derive(Debug, PartialEq, Clone)]
struct Run {
    spans: Vec<(u32, u64)>,
    bounds: (u64, u64),
}
fn insert(runs: &mut BTreeMap<Vec<u8>, Run>, suffix: &[u8], start: u64, end: u64) -> bool {
    if let Some(run) = runs.get_mut(suffix) {
        run.spans.push((1, start));
        run.bounds = (run.bounds.0.min(start), run.bounds.1.max(end));
        if end == 0 {
            return true;
        }
    } else {
        runs.insert(suffix.to_vec(), Run { spans: vec![(0, start)], bounds: (start, end) });
    }
    false
}
fn cut(pages: &mut BTreeMap<usize, Vec<u8>>, len: usize) {
    if let Some(page) = pages.get_mut(&(len / 4)) {
        page[len % 4..].fill(0);
    }
    if let Some(page) = pages.get_mut(&9) {
        page.clear();
    }
}
fn count(counts: &mut BTreeMap<u8, u32>, of: u8) -> Option<u32> {
    let n = counts.get_mut(&of)?;
    *n += 1;
    Some(*n)
}
#[test]
fn in_a_tree() {
    let mut runs = BTreeMap::new();
    assert!(!insert(&mut runs, b"b", 5, 6) && !insert(&mut runs, b"a", 1, 2) && !insert(&mut runs, b"b", 3, 9));
    assert!(insert(&mut runs, b"a", 0, 0));
    assert_eq!(runs.len(), 2);
    assert_eq!(runs.get(&b"b"[..]), Some(&Run { spans: vec![(0, 5), (1, 3)], bounds: (3, 9) }));
    assert_eq!(runs.get(&b"a"[..]), Some(&Run { spans: vec![(0, 1), (1, 0)], bounds: (0, 2) }));
    let mut pages = BTreeMap::from([(1, vec![1, 2, 3, 4]), (2, vec![5, 6, 7, 8])]);
    cut(&mut pages, 5);
    assert_eq!(pages.into_values().collect::<Vec<_>>(), [vec![1, 0, 0, 0], vec![5, 6, 7, 8]]);
    let mut counts = BTreeMap::from([(1u8, 7u32)]);
    assert_eq!((count(&mut counts, 1), count(&mut counts, 2), count(&mut counts, 1)), (Some(8), None, Some(9)));
}
struct Kept {
    own: Vec<u32>,
}
impl Kept {
    fn own(&self) -> &Vec<u32> {
        &self.own
    }
}
#[test]
fn slices() {
    let kept = Kept { own: vec![4, 5] };
    assert_eq!(**kept.own(), *vec![4, 5]);
    let bytes: Vec<u8> = (0..20).collect();
    let mut state = vec![0; 4];
    let read = |buffer: &mut [u8], at: usize| {
        buffer.copy_from_slice(&bytes[at..at + buffer.len()]);
        true
    };
    assert!(read(&mut state, 7));
    assert_eq!(state, [7, 8, 9, 10]);
}
pub fn two(lists: [Vec<u8>; 2]) -> Vec<u8> {
    let [mut a, b] = lists;
    a.extend(b);
    a
}
#[test]
fn both_lists() {
    assert_eq!(two([vec![1], vec![2]]), [1, 2]);
}

fn pad<const N: usize>(dst: &mut [u8], pattern: [u8; N]) {
    let (chunks, tail) = dst.as_chunks_mut::<N>();
    chunks.fill(pattern);
    tail.copy_from_slice(&pattern[..tail.len()]);
}
fn zeroed(dst: &mut [u8], from: usize, word: [u8; 4]) -> bool {
    let (words, rest) = dst[from..].as_chunks_mut::<4>();
    rest.fill(0);
    for to in words {
        *to = word;
    }
    rest.is_empty()
}
fn number_words(dst: &mut [u8]) {
    let (words, rest) = dst.as_chunks_mut::<4>();
    words.iter_mut().enumerate().for_each(|(i, word)| *word = (i as u32).to_be_bytes());
    rest.iter_mut().zip([1, 0]).for_each(|(byte, nop)| *byte = nop);
}
#[test]
fn halves_to_change() {
    let mut bytes = vec![9; 8];
    pad(&mut bytes, [1, 2, 3]);
    assert_eq!(bytes, [1, 2, 3, 1, 2, 3, 1, 2]);
    assert!(!zeroed(&mut bytes, 2, [5, 6, 7, 8]) && zeroed(&mut bytes, 4, [4; 4]));
    assert_eq!(bytes, [1, 2, 5, 6, 4, 4, 4, 4]);
    let mut bytes = [7; 9];
    number_words(&mut bytes);
    assert_eq!(bytes, [0, 0, 0, 0, 0, 0, 0, 1, 1]);
}

fn merged(parts: &[(usize, &[u8])]) -> Vec<(usize, Vec<u8>)> {
    let mut writes: Vec<(usize, Vec<u8>)> = Vec::new();
    for &(start, bytes) in parts {
        match writes.last_mut() {
            Some((at, data)) if *at + data.len() == start && data.len() < 6 => data.extend_from_slice(bytes),
            _ => writes.push((start, bytes.to_vec())),
        }
    }
    writes
}
#[test]
fn parts_of_what_was_found() {
    let writes = merged(&[(1, b"ab"), (3, b"cdef"), (7, b"g"), (9, b"h")]);
    assert_eq!(writes, [(1, b"abcdef".to_vec()), (7, b"g".to_vec()), (9, b"h".to_vec())]);
    let mut sets = vec![BTreeSet::new(), BTreeSet::from([1u8])];
    assert!(!sets.iter().all(BTreeSet::is_empty));
    sets.pop();
    assert!(sets.iter().all(BTreeSet::is_empty));
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Name(Vec<u8>);
impl std::borrow::Borrow<[u8]> for Name {
    fn borrow(&self) -> &[u8] {
        &self.0
    }
}
#[test]
fn found_by_what_a_name_lends() {
    let mut table = std::collections::HashMap::from([(Name(b"ab".to_vec()), 1), (Name(Vec::new()), 2)]);
    let bytes = b"xab";
    assert_eq!((table.get(&bytes[1..]), table.get(&bytes[..1])), (Some(&1), None));
    assert!(table.contains_key(&bytes[3..]) && table.contains_key(&Name(b"ab".to_vec())));
    assert_eq!((table.remove(&bytes[1..]), table.len()), (Some(1), 1));
    let tree = BTreeMap::from([(Name(b"b".to_vec()), 1), (Name(b"a".to_vec()), 2)]);
    assert_eq!((tree.get(&bytes[1..2]), tree.contains_key(&bytes[..1])), (Some(&2), false));
}
#[test]
fn whether_a_stream_is_a_terminal() {
    use std::io::IsTerminal;
    let shown = [std::io::stdout().is_terminal(), std::io::IsTerminal::is_terminal(&std::io::stderr())];
    assert_eq!(shown.iter().filter(|x| **x).count(), 0);
}

fn joined(mut fields: Vec<(usize, Vec<u8>)>) -> Vec<(usize, Vec<u8>)> {
    fields.dedup_by(|(start, field), (at, previous)| {
        if *at + previous.len() != *start {
            return false;
        }
        previous.extend_from_slice(field);
        true
    });
    fields
}
fn runs_reversed(items: &[(u8, u8)]) -> Vec<(u8, u8)> {
    let mut ordered = Vec::new();
    for run in items.chunk_by(|a, b| a.0 == b.0).rev() {
        ordered.extend_from_slice(run);
    }
    ordered
}
#[test]
fn neighbours() {
    let fields = vec![(1, b"ab".to_vec()), (3, b"c".to_vec()), (4, b"d".to_vec()), (6, b"e".to_vec())];
    assert_eq!(joined(fields), [(1, b"abcd".to_vec()), (6, b"e".to_vec())]);
    assert_eq!(joined(Vec::new()), []);
    assert_eq!(runs_reversed(&[(3, 1), (3, 2), (2, 1), (1, 5), (1, 6)]), [(1, 5), (1, 6), (2, 1), (3, 1), (3, 2)]);
}

#[derive(Default, Debug, PartialEq)]
struct Rest {
    span: std::ops::Range<usize>,
    cache: std::cell::RefCell<BTreeMap<u8, u8>>,
    boxed: Box<(u8, Vec<u8>)>,
}
fn without<'a>(names: &[&'a [u8]], gone: &[u8]) -> (Vec<&'a [u8]>, bool) {
    let mut set: std::collections::HashSet<&[u8]> = names.iter().copied().collect();
    let was = set.remove(gone) && !set.remove(gone);
    let mut rest: Vec<_> = set.into_iter().collect();
    rest.sort();
    (rest, was)
}
#[test]
fn defaults_and_removals() {
    let rest = Rest::default();
    rest.cache.borrow_mut().insert(1, 2);
    assert_eq!((rest.span.clone(), rest.boxed.1.len(), rest.cache.borrow().len()), (0..0, 0, 1));
    assert_eq!(without(&[b"b", b"a", b"c"], b"b"), (vec![&b"a"[..], b"c"], true));
    assert_eq!(without(&[b"b"], b"x"), (vec![&b"b"[..]], false));
    let texts = ["one".to_string(), "two".to_string()];
    let mut map = std::collections::HashMap::from([(texts[0].as_str(), 3), (texts[1].as_str(), 4)]);
    assert_eq!((map.remove("one"), map.remove(texts[0].as_str()).is_none(), map.len()), (Some(3), true, 1));
    assert_eq!(map["two"], 4);
}

struct Ids<V> {
    entries: Vec<(u32, V)>,
}
type Pairs<'a, V> = std::iter::Map<std::slice::Iter<'a, (u32, V)>, fn(&(u32, V)) -> (&u32, &V)>;
impl<V> Ids<V> {
    fn iter(&self) -> Pairs<'_, V> {
        self.entries.iter().map(|(id, value)| (id, value))
    }
}
#[test]
fn a_function_pointer_in_an_iterator() {
    let ids = Ids { entries: vec![(1, "a"), (2, "bc")] };
    assert_eq!(ids.iter().map(|(id, value)| *id as usize + value.len()).sum::<usize>(), 6);
    for (id, value) in ids.iter() {
        assert!(*id as usize == value.len());
    }
}

fn run_offsets(lengths: impl ExactSizeIterator<Item = usize>) -> Vec<usize> {
    let mut offsets = Vec::with_capacity(lengths.len() + 1);
    let mut total = 0usize;
    offsets.push(total);
    for len in lengths {
        total = total.checked_add(len).expect("combined run length overflow");
        offsets.push(total);
    }
    offsets
}
#[test]
fn a_length_and_then_the_items() {
    let runs = [b"ab".to_vec(), Vec::new(), b"cde".to_vec()];
    assert_eq!(run_offsets(runs.iter().map(|run| run.len())), [0, 2, 2, 5]);
    assert_eq!(run_offsets(runs.iter().map(Vec::len)), [0, 2, 2, 5]);
}

/// The set bits of `blocks`, each with an item of its own.
struct Placed {
    blocks: Vec<u64>,
    stored: Vec<(u32, bool)>,
}
impl Placed {
    fn sections(&self) -> impl Iterator<Item = usize> + Clone + '_ {
        self.blocks.iter().enumerate().flat_map(|(at, &own)| {
            let after = |&own: &u64| Some(own & own.wrapping_sub(1)).filter(|&own| own != 0);
            let first = Some(own).filter(|&own| own != 0);
            std::iter::successors(first, after).map(move |own| at * 64 + own.trailing_zeros() as usize)
        })
    }
    fn kept(&self) -> impl Iterator<Item = (usize, &(u32, bool))> + Clone {
        self.sections().zip(&self.stored).filter(|(_, stored)| !stored.1)
    }
    fn for_each_kept(&mut self, mut change: impl FnMut(usize, &mut (u32, bool))) {
        for (section, stored) in self.sections().collect::<Vec<_>>().into_iter().zip(&mut self.stored) {
            if !stored.1 {
                change(section, stored);
            }
        }
    }
}
#[test]
fn places_in_loops_beside_a_list() {
    let mut placed =
        Placed { blocks: vec![0b1010, 0, 1 << 63 | 1], stored: vec![(5, false), (6, true), (7, false), (8, false)] };
    assert_eq!(placed.kept().map(|(at, stored)| (at, stored.0)).collect::<Vec<_>>(), [(1, 5), (128, 7), (191, 8)]);
    placed.for_each_kept(|at, stored| stored.0 += at as u32);
    let mut sum = 0;
    for (at, &(value, _)) in placed.kept() {
        if at == 191 {
            break;
        }
        sum += value;
    }
    assert_eq!((sum, placed.kept().count()), (6 + 135, 3));
    placed.stored.pop();
    assert!(placed.kept().any(|(at, _)| at == 128) && placed.kept().all(|(at, _)| at < 191));
}

#[derive(PartialEq, Eq, Hash)]
struct UnitKey<'a> {
    before: &'a str,
    after: &'a str,
}
#[test]
fn lists_by_what_names_lend() {
    let names = ["ab.x", "cd.y", "ab.z", "ab.x", "ab.x"];
    let key = |name: &'static str| UnitKey { before: &name[..2], after: &name[3..] };
    use std::collections::HashMap;
    let mut by_unit: HashMap<UnitKey<'_>, std::collections::VecDeque<usize>> = HashMap::default();
    let mut texts: HashMap<&str, String> = HashMap::new();
    for (index, name) in names.into_iter().enumerate() {
        by_unit.entry(key(name)).or_default().push_back(index);
        texts.entry(&name[..2]).or_insert_with(|| name.to_ascii_uppercase()).push('!');
        if index == 3 {
            std::hint::cold_path();
            texts.entry("cd").or_insert(String::from("never")).clear();
        }
    }
    let mut ends: HashMap<UnitKey<'_>, (usize, usize)> = HashMap::new();
    for (index, name) in names.into_iter().enumerate() {
        match ends.entry(key(name)) {
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert((index, index));
            }
            std::collections::hash_map::Entry::Occupied(entry) if index == 4 => {
                assert_eq!(entry.remove(), (0, 3));
            }
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                let (first, last) = entry.get_mut();
                if *last + 1 != index {
                    assert_eq!(*first, 0);
                }
                *last = index;
            }
        }
    }
    assert_eq!((ends.len(), ends[&key("cd.y")], ends.contains_key(&key("ab.x"))), (2, (1, 1), false));
    let firsts: Vec<Option<usize>> = ["ab.z", "ab.x", "ab.z"]
        .into_iter()
        .map(|name| {
            let (first, _) = ends.get_mut(&key(name))?;
            *first += 1;
            Some(*first)
        })
        .collect();
    assert_eq!(firsts, [Some(3), None, Some(4)]);
    let found: Vec<_> = names.iter().map(|name| by_unit.get_mut(&key(name)).unwrap().pop_front()).collect();
    assert_eq!(found, [Some(0), Some(1), Some(2), Some(3), Some(4)]);
    assert_eq!((texts["ab"].as_str(), texts["cd"].as_str(), by_unit.len()), ("AB.X!!!!", "", 3));
}

struct Listed(Vec<Option<Box<String>>>);
impl std::ops::Deref for Listed {
    type Target = Vec<Option<Box<String>>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
struct Holder {
    listed: Listed,
}
fn within(item: &Option<Box<String>>) -> Option<&String> {
    match item {
        Some(text) => Some(text),
        None => None,
    }
}
impl Holder {
    fn index(&self, length: usize) -> Option<usize> {
        self.listed.iter().position(|item| within(item).is_some_and(|text| text.len() == length))
    }
    fn output(&self, length: usize) -> Option<&String> {
        within(&self.listed[self.index(length)?])
    }
}
#[test]
fn an_item_of_a_list_behind_a_call() {
    let holder = Holder { listed: Listed(vec![None, Some(Box::new("ab".to_string())), Some(Box::default())]) };
    assert_eq!((holder.output(2).unwrap(), holder.output(0).unwrap()), (&"ab".to_string(), &String::new()));
    assert!(holder.output(1).is_none());
}

#[test]
fn texts_of_an_array_made_in_a_loop() {
    let mut at = 0;
    let names = std::iter::from_fn(|| {
        let name = ["a", "b", "a"].get(at).copied();
        at += 1;
        name
    });
    let mut seen: std::collections::HashMap<&str, usize> = std::collections::HashMap::new();
    for name in names {
        *seen.entry(name).or_insert(0) += 1;
    }
    assert_eq!((seen["a"], seen["b"], at), (2, 1, 4));
}

struct Counted<'a> {
    name: &'a [u8],
    values: Vec<(u32, &'a [u8])>,
    count: usize,
}
fn rows(bytes: &[u8]) -> Option<Counted<'_>> {
    let (name, rest) = bytes.split_at_checked(2)?;
    let (groups, left) = rest.as_chunks::<3>();
    if groups.len() != name[0] as usize || !left.is_empty() {
        return None;
    }
    let values = groups.iter().map(|group| (u32::from(group[0]) + u32::from(group[2]), name));
    Some(Counted { name, values: values.collect(), count: if groups.is_empty() { 0 } else { groups.len() } })
}
#[test]
fn groups_counted_in_a_function_that_lends() {
    let found = rows(&[2, 9, 1, 0, 2, 3, 0, 4]).unwrap();
    assert_eq!((found.name, found.count), (&[2u8, 9][..], 2));
    assert_eq!(found.values, [(3, &[2u8, 9][..]), (7, &[2, 9])]);
    assert!(rows(&[2, 9, 1, 0, 2, 3, 0]).is_none() && rows(&[0, 1]).unwrap().count == 0);
}

struct Names {
    text: [u8; 5],
    data: [u8; 5],
}
static NAMES: Names = Names { text: *b".text", data: *b".data" };
static COLLECTORS: [&[u8]; 3] = [&NAMES.text, &NAMES.data, b".bss"];
fn collected(at: usize) -> &'static [u8] {
    COLLECTORS[at]
}
#[test]
fn a_static_that_refers_to_another() {
    assert_eq!((collected(0), collected(1), collected(2)), (&b".text"[..], &NAMES.data[..], &b".bss"[..]));
}

#[test]
fn peeked_values_that_move() {
    let mut texts = (0..5).filter(|n| n % 3 != 1).map(|n| (n, "x".repeat(n))).peekable();
    let mut taken = Vec::new();
    for limit in 0..5 {
        assert_eq!(texts.peek().is_none(), limit == 4);
        while let Some((n, text)) = texts.next_if(|(n, text)| *n <= limit && text.len() <= limit) {
            taken.push(format!("{limit}{n}{text}"));
        }
    }
    assert_eq!(taken, ["00", "22xx", "33xxx"]);
    let mut words = vec!["a".to_string(), "b".to_string(), "c".to_string()].into_iter().peekable();
    assert_eq!(words.peek().map(|word| word.as_str()), Some("a"));
    assert_eq!(words.next_if_eq("b"), None);
    assert_eq!(words.next_if_eq("a"), Some("a".to_string()));
    assert_eq!(words.next_if(|word| word == "a"), None);
    assert_eq!((words.next(), words.collect::<Vec<_>>()), (Some("b".to_string()), vec!["c".to_string()]));
}

struct Measured<'a> {
    names: &'a [&'a str],
    lengths: &'a mut [usize],
    next: usize,
}
impl Measured<'_> {
    fn measure(&mut self) -> Result<usize, usize> {
        let (Some(name), Some(slot)) = (self.names.get(self.next), self.lengths.get_mut(self.next)) else {
            return Err(self.next);
        };
        *slot += name.len();
        self.next += 1;
        Ok(*slot)
    }
}
#[test]
fn two_lookups_at_once() {
    let mut lengths = [1, 2];
    let mut measured = Measured { names: &["a", "bcd", "e"], lengths: &mut lengths, next: 0 };
    assert_eq!((measured.measure(), measured.measure(), measured.measure()), (Ok(2), Ok(5), Err(2)));
    let mut short = Measured { names: &["a"], lengths: &mut lengths, next: 0 };
    assert_eq!((short.measure(), short.measure()), (Ok(3), Err(1)));
    assert_eq!(lengths, [3, 5]);
}

struct Ordered {
    names: Vec<String>,
    order: std::sync::OnceLock<Box<[usize]>>,
}
impl Ordered {
    fn place(&self, name: &str) -> Option<usize> {
        let order = self.order.get_or_init(|| {
            let mut order: Vec<usize> = (0..self.names.len()).collect();
            order.sort_by(|&a, &b| self.names[a].cmp(&self.names[b]));
            order.into_boxed_slice()
        });
        let at = order.partition_point(|&at| self.names[at].as_str() < name);
        order.get(at).copied().filter(|&at| self.names[at] == name)
    }
}
#[test]
fn a_search_in_a_list_that_a_cell_holds() {
    let names = ["c", "a", "b"].map(str::to_string).to_vec();
    let sorted = Ordered { names, order: std::sync::OnceLock::new() };
    assert_eq!((sorted.place("a"), sorted.place("c"), sorted.place("d")), (Some(1), Some(0), None));
}

#[derive(Default)]
struct Lines {
    lines: Vec<String>,
    longest: std::cell::OnceCell<usize>,
}
impl std::ops::Deref for Lines {
    type Target = [String];
    fn deref(&self) -> &[String] {
        &self.lines
    }
}
fn widest(lines: &[String]) -> usize {
    lines.iter().map(String::len).max().unwrap_or(0)
}
#[test]
fn a_list_behind_a_deref_as_an_argument() {
    let mut lines = Lines::default();
    lines.lines.extend(["a".to_string(), "bcd".to_string()]);
    let lent = &lines;
    assert_eq!((widest(lent), *lines.longest.get_or_init(|| widest(&lines) + 1)), (3, 4));
}

enum Text {
    Raw(Vec<u8>),
    Plain(String),
    Any,
}
impl Text {
    fn text(&self) -> &str {
        match self {
            Self::Raw(bytes) => std::str::from_utf8(bytes).expect("a text"),
            Self::Plain(text) => text,
            Self::Any => "*",
        }
    }
}
fn first_byte(text: &Text) -> Option<u8> {
    text.text().as_bytes().first().copied()
}
#[test]
fn the_bytes_of_one_of_some_texts() {
    let texts = [Text::Raw(b"ab".to_vec()), Text::Plain("cd".into()), Text::Any, Text::Plain(String::new())];
    assert_eq!(texts.iter().map(first_byte).collect::<Vec<_>>(), [Some(b'a'), Some(b'c'), Some(b'*'), None]);
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Node {
    name: String,
    children: Vec<Node>,
}
#[test]
fn a_set_of_trees() {
    let leaf = |name: &str| Node { name: name.into(), children: Vec::new() };
    let tree = |a: &str, b: &str| Node { name: "root".into(), children: vec![leaf(a), leaf(b)] };
    let mut seen = std::collections::HashSet::new();
    assert!(seen.insert(tree("a", "b")) && seen.insert(tree("b", "a")) && !seen.insert(tree("a", "b")));
    assert!(seen.contains(&tree("b", "a")) && !seen.contains(&leaf("root")));
}

struct Stretch {
    first: u32,
    last: u32,
}
#[test]
fn arrays_of_values_that_move() {
    let stretches = [Stretch { first: 1, last: 2 }, Stretch { first: 5, last: 9 }];
    assert_eq!(stretches.map(|s| (s.last - s.first, s.first)), [(1, 1), (4, 5)]);
    let (mut a, mut b) = (vec![1], vec![2, 3]);
    let lengths = [&mut a, &mut b].map(|list| {
        list.push(7);
        list.len()
    });
    assert_eq!((lengths, a, b), ([2, 3], vec![1, 7], vec![2, 3, 7]));
}

struct Library {
    name: String,
    exports: Vec<u32>,
}
fn export(libraries: &mut Vec<Library>, name: &str, export: u32) {
    let library = match libraries.iter_mut().position(|library| library.name == name) {
        Some(index) => &mut libraries[index],
        None => {
            libraries.push(Library { name: name.into(), exports: Vec::new() });
            libraries.last_mut().unwrap()
        }
    };
    library.exports.push(export);
}
fn stretch(stretches: &mut Vec<Stretch>, end: &mut u32, to: u32) {
    let last = match stretches.last_mut() {
        Some(stretch) => &mut stretch.last,
        None => &mut *end,
    };
    if to <= *last + 2 {
        *last = to.max(*last);
        return;
    }
    stretches.push(Stretch { first: to, last: to });
}
#[test]
fn the_item_that_is_found_or_added() {
    let mut libraries = Vec::new();
    for (at, name) in ["b", "a", "b", "c", "a"].iter().enumerate() {
        export(&mut libraries, name, at as u32);
    }
    let shown: Vec<_> = libraries.iter().map(|library| format!("{}{:?}", library.name, library.exports)).collect();
    assert_eq!(shown, ["b[0, 2]", "a[1, 4]", "c[3]"]);
    let (mut stretches, mut end) = (Vec::new(), 1);
    for to in [2, 4, 8, 7, 10, 20] {
        stretch(&mut stretches, &mut end, to);
    }
    assert_eq!((end, stretches.iter().map(|s| (s.first, s.last)).collect::<Vec<_>>()), (4, vec![(8, 10), (20, 20)]));
}

#[test]
fn small_functions() {
    assert_eq!([0u64, 1, 12, u64::MAX, 1 << 63].map(u64::isolate_lowest_one), [0, 1, 4, 1, 1 << 63]);
    assert_eq!(("\t\u{b} a\u{a0} \x0c".trim_ascii(), " \r\n".trim_ascii_start()), ("\u{b} a\u{a0}", ""));
    assert_eq!(" a ".trim_ascii_end(), " a");
    let mut texts = ["a", "b", "c"].map(String::from).to_vec();
    texts.splice(1..1, ["x", "y"].map(String::from));
    texts.splice(3.., ["z".to_string()]);
    assert_eq!((texts.iter().len(), texts.concat()), (4, "axyz".to_string()));
}

struct Import {
    index: u32,
    place: usize,
}
fn placed<'a>(imports: &mut std::collections::HashMap<&'a str, Import>, name: &str, place: usize) -> Option<(u32, usize)> {
    let import = imports.get_mut(name)?;
    if import.place == usize::MAX {
        import.place = place;
    }
    Some((import.index, import.place))
}
#[test]
fn a_struct_of_numbers_in_a_map_by_lent_names() {
    let mut imports = std::collections::HashMap::from([("a", Import { index: 3, place: usize::MAX })]);
    imports.insert("b", Import { index: 4, place: 1 });
    let found = ["a", "b", "c", "a"].map(|name| placed(&mut imports, name, name.len() + 6));
    assert_eq!(found, [Some((3, 7)), Some((4, 1)), None, Some((3, 7))]);
}

fn move_over(limit: usize, (from, to): (&mut Vec<u32>, &mut Vec<u32>), (moved, step, name): (&mut Option<usize>, usize, &str)) -> String {
    if from.len() <= limit {
        return format!("{name} is done");
    }
    let mut count = 0;
    while count < step && let Some(x) = from.pop() {
        to.push(x);
        count += 1;
    }
    *moved = Some(moved.unwrap_or(0) + count);
    move_over(limit, (from, to), (&mut *moved, step + 1, name))
}
fn words<'a>(text: &'a str, (seen, longest): (&mut Vec<&'a str>, &mut usize), (mut at, _): (usize, &mut u8)) -> &'a str {
    let first = seen.len();
    for word in text.split(' ') {
        at += word.len();
        *longest = word.len().max(*longest);
        seen.push(word);
    }
    if at > 5 { seen[first] } else { seen[seen.len() - 1] }
}
#[test]
fn tuples_with_a_mut_part() {
    let (mut from, mut to) = ((1..9).collect::<Vec<u32>>(), Vec::new());
    let mut moved = None;
    assert_eq!(move_over(1, (&mut from, &mut to), (&mut moved, 2, "it")), "it is done");
    assert_eq!((moved, from, to), (Some(8), vec![], vec![8, 7, 6, 5, 4, 3, 2, 1]));
    let (mut seen, mut longest, mut none) = (Vec::new(), 0, 0);
    let mut found = Vec::new();
    for text in ["a bc", "def ghij k", "lm no"] {
        found.push(words(text, (&mut seen, &mut longest), (found.len(), &mut none)));
    }
    assert_eq!((seen.len(), longest, found), (7, 4, vec!["bc", "def", "lm"]));
}

struct Region {
    name: String,
    room: u64,
    size: u64,
}
fn make_room(regions: &mut [Region], name: &str, size: u64) -> bool {
    let at = regions.iter().position(|region| region.name == name);
    if let Some(region) = at.map(|i| &mut regions[i])
        && region.room >= size
    {
        region.size = size;
        return true;
    }
    false
}
fn range_mut(bytes: &mut [u8], at: usize, len: usize) -> Option<&mut [u8]> {
    bytes.get_mut(at..at.checked_add(len)?)
}
#[test]
fn places_that_may_be_there() {
    let region = |name: &str, room| Region { name: name.into(), room, size: 0 };
    let mut regions = [region("a", 4), region("b", 9)];
    assert_eq!(["b", "c", "a", "a"].map(|name| make_room(&mut regions, name, 5)), [true, false, false, false]);
    assert_eq!((regions[0].size, regions[1].size), (0, 5));
    let mut bytes = [0u8; 6];
    range_mut(&mut bytes, 1, 3).unwrap().fill(7);
    if let Some(part) = range_mut(&mut bytes, 4, 2) {
        part[1] = 9;
    }
    assert!(range_mut(&mut bytes, 2, usize::MAX).is_none() && range_mut(&mut bytes, 5, 2).is_none());
    assert_eq!(bytes, [0, 7, 7, 7, 0, 9]);
    assert_eq!(range_mut(&mut bytes, 1, 4).map(|part| part.len()), Some(4));
    assert_eq!(bytes.first_mut().map(|byte| std::mem::replace(byte, 3)), Some(0));
    assert_eq!((bytes[0], range_mut(&mut bytes, 9, 4).map(|part| part[0])), (3, None));
}

struct ByteRows {
    rows: Vec<u8>,
}
impl ByteRows {
    fn iter(&self) -> impl ExactSizeIterator<Item = (u8, u8)> + '_ {
        self.rows.chunks_exact(2).map(|row| (row[0], row[1]))
    }
}
fn joined_rows(ranges: impl ExactSizeIterator<Item = (u8, u8)>) -> Vec<(u8, u8)> {
    let most = ranges.len();
    let mut found: Vec<(u8, u8)> = Vec::with_capacity(most.min(1));
    for (from, to) in ranges {
        match found.last_mut() {
            Some(last) if from <= last.1 => last.1 = to.max(last.1),
            _ => {
                if found.len() == found.capacity() {
                    found.reserve_exact(most - found.len());
                }
                found.push((from, to));
            }
        }
    }
    found
}
#[test]
fn lengths_of_iterators() {
    let rows = ByteRows { rows: vec![1, 3, 2, 5, 7, 8, 9, 9, 4] };
    assert_eq!((rows.iter().len(), joined_rows(rows.iter())), (4, vec![(1, 5), (7, 8), (9, 9)]));
}

enum Spans {
    Listed(Vec<(u32, u32)>),
    Even { count: u32 },
    Nothing,
}
#[derive(Clone, Copy)]
enum SpanView<'a> {
    Listed(&'a [(u32, u32)]),
    Even { count: u32 },
}
impl Spans {
    fn view(&self) -> SpanView<'_> {
        match self {
            Self::Listed(spans) => SpanView::Listed(spans),
            Self::Even { count } => SpanView::Even { count: *count },
            Self::Nothing => SpanView::Listed(&[]),
        }
    }
}
fn covered(spans: SpanView<'_>) -> u32 {
    match spans {
        SpanView::Listed(list) => list.iter().map(|(from, to)| to - from).sum(),
        SpanView::Even { count } => count * 2,
    }
}
#[test]
fn views_of_a_choice() {
    let listed = Spans::Listed(vec![(1, 4), (6, 7)]);
    let sizes = [covered(listed.view()), covered(Spans::Even { count: 3 }.view()), covered(Spans::Nothing.view())];
    assert_eq!(sizes, [4, 6, 0]);
}

fn sorted_words<'a>(text: &'a str) -> (Vec<&'a str>, Vec<&'a str>) {
    let mut lists: [Vec<&str>; 2] = Default::default();
    for word in text.split(' ') {
        lists[word.len() % 2].push(word);
    }
    let [even, odd] = lists;
    (odd, even)
}
#[test]
fn an_array_of_lists_taken_apart() {
    let text = "to be a cat or fish".to_string();
    assert_eq!(sorted_words(&text), (vec!["a", "cat"], vec!["to", "be", "or", "fish"]));
    assert_eq!("a\tb\r\nc é\n".replace(['\t', '\r', '\n'], " "), "a b  c é ");
    assert_eq!("/a//b".trim_start_matches(std::path::is_separator), "a//b");
    let shared: std::sync::Arc<str> = "abc".into();
    let whole: &str = &shared;
    assert_eq!((whole.len(), &shared[1..]), (3, "bc"));
}

struct Down(u32);
impl Iterator for Down {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        self.0 = self.0.checked_sub(1)?;
        Some(self.0)
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0 as usize, Some(self.0 as usize))
    }
}
impl ExactSizeIterator for Down {}
struct Start(u32);
impl Start {
    fn iter(&self) -> Down {
        Down(self.0)
    }
}

#[derive(Clone, Copy, PartialEq)]
#[repr(u8)]
enum Width {
    Two = 2,
    Four = 4,
}
enum Field {
    Fixed(Width),
    Free,
}
#[test]
fn an_iterator_that_says_its_size() {
    let start = Start(4);
    assert_eq!((start.iter().len(), start.iter().sum::<u32>()), (4, 6));
    let fits = |field: &Field, width: u8| matches!(field, Field::Fixed(w) if *w as u8 == width);
    let fields = [Field::Fixed(Width::Two), Field::Free, Field::Fixed(Width::Four)];
    assert_eq!(fields.iter().map(|field| fits(field, 4)).collect::<Vec<_>>(), [false, false, true]);
    let parts = [std::ffi::OsStr::new("lib"), std::ffi::OsStr::new("z.a")];
    let name = std::ffi::OsString::from_iter(parts);
    assert_eq!(name, "libz.a");
}

#[test]
fn the_lists_of_two_tables() {
    let table = |rows: &[(&'static str, &[u32])]| -> std::collections::HashMap<&'static str, Vec<u32>> {
        rows.iter().map(|(name, list)| (*name, list.to_vec())).collect()
    };
    let mut all = table(&[("a", &[1, 2]), ("b", &[3])]);
    for (name, list) in table(&[("b", &[4]), ("c", &[5, 6]), ("a", &[7])]) {
        all.entry(name).or_default().extend(list);
    }
    assert_eq!(["a", "b", "c"].map(|name| all[name].len()), [3, 2, 2]);
    assert_eq!((&all["a"], &all["b"]), (&vec![1, 2, 7], &vec![3, 4]));
}

struct Part {
    exports: std::ops::Range<usize>,
    names: std::ops::Range<usize>,
}
#[test]
fn a_function_that_gives_a_range() {
    let parts = [Part { exports: 0..2, names: 0..0 }, Part { exports: 2..5, names: 1..3 }];
    let holder = |index: usize, range_of: fn(&Part) -> &std::ops::Range<usize>| {
        parts.iter().position(|part| range_of(part).contains(&index))
    };
    assert_eq!((holder(3, |part| &part.exports), holder(0, |part| &part.names)), (Some(1), None));
}

#[test]
fn the_start_and_the_end_of_a_list() {
    let list: Vec<u8> = (0..9).collect();
    let ends = [7u8, 8];
    assert_eq!((&list[..3], &list[list.len() - ends.len()..]), (&[0u8, 1, 2][..], &ends[..]));
}

#[test]
fn an_array_of_texts_is_mapped() {
    struct Name(String);
    let names = ["ab".repeat(2), "-".repeat(3) + "a"].map(Name);
    assert_eq!(names.map(|name| name.0.len()), [4, 4]);
}

#[test]
fn a_numbered_list_is_entered_later() {
    let list = [3u32, 5, 7, 9];
    let after = |n: usize| list.iter().enumerate().skip(n).map(|(at, x)| (at, *x)).collect::<Vec<_>>();
    assert_eq!((after(0).len(), after(3), after(9)), (4, vec![(3, 9)], vec![]));
    let mut seen = Vec::new();
    for (at, x) in list[1..].iter().enumerate().skip(after(2).len()) {
        seen.push((at, *x));
    }
    assert_eq!(seen, [(2, 9)]);
    assert_eq!(list.iter().skip(1).enumerate().skip(1).find(|(_, x)| **x > 5), Some((1, &7)));
}

struct Commands {
    items: Vec<u32>,
}
impl std::ops::Deref for Commands {
    type Target = Vec<u32>;
    fn deref(&self) -> &Vec<u32> {
        &self.items
    }
}
struct Script {
    commands: Commands,
    first: std::cell::OnceCell<usize>,
}
impl Script {
    fn at(&self, x: u32) -> Option<usize> {
        let first = *self.first.get_or_init(|| 1);
        self.commands.iter().skip(first).position(|&c| c == x).map(|at| at + first)
    }
    fn command(&self, x: u32) -> Option<&u32> {
        Some(&self.commands[self.at(x)?])
    }
}
#[test]
fn an_index_that_a_cell_gives() {
    let script = Script { commands: Commands { items: vec![4, 6, 8] }, first: std::cell::OnceCell::new() };
    assert_eq!((script.command(8), script.command(4)), (Some(&8), None));
}

#[test]
fn numbers_that_do_not_fit() {
    let texts = |x: i64| [i8::try_from(x).err(), u8::try_from(x).err()].map(|e| e.map(|e| format!("{e} {e:?} {e:#?}")));
    let large =
        "number too large to fit in target type TryFromIntError(PosOverflow) TryFromIntError(\n    PosOverflow,\n)";
    let small =
        "number too small to fit in target type TryFromIntError(NegOverflow) TryFromIntError(\n    NegOverflow,\n)";
    assert_eq!(texts(300), [Some(large.to_owned()), Some(large.to_owned())]);
    assert_eq!(texts(-129), [Some(small.to_owned()), Some(small.to_owned())]);
    assert_eq!(texts(200), [Some(large.to_owned()), None]);
    let wide = |x: i128| (i64::try_from(x).err().map(|e| e.to_string()), u64::try_from(x).err().map(|e| e.to_string()));
    assert_eq!(wide(-1), (None, Some("number too small to fit in target type".into())));
    assert_eq!(wide(1 << 63), (Some("number too large to fit in target type".into()), None));
    assert_eq!(u32::try_from(u128::MAX).unwrap_err().to_string(), "number too large to fit in target type");
}

struct Directives {
    start: usize,
    values: Vec<(u8, Option<Vec<u8>>)>,
}
impl Directives {
    fn of(&self, kind: u8) -> impl Iterator<Item = &[u8]> + '_ {
        let values = &self.values[self.start..];
        values.iter().filter(move |(of, _)| *of == kind).filter_map(|(_, value)| value.as_deref())
    }
}
fn exports(from: &Directives, automatic: bool) -> impl Iterator<Item = &[u8]> + '_ {
    let mut left_out = automatic.then(|| from.of(1).filter(|v| !v.is_empty())).into_iter().flatten().peekable();
    let end = left_out.peek().map(|_| &b""[..]);
    left_out.chain(end).chain(from.of(2))
}
#[test]
fn an_iterator_on_a_condition() {
    let value = |x: &str| Some(x.as_bytes().to_vec());
    let values = vec![(1, value("z")), (1, value("ab")), (2, value("c")), (1, value("")), (1, None), (2, value(""))];
    let from = Directives { start: 1, values };
    let shown = |automatic| exports(&from, automatic).map(<[u8]>::to_vec).collect::<Vec<_>>();
    assert_eq!(shown(true), [&b"ab"[..], b"", b"c", b""]);
    assert_eq!(shown(false), [&b"c"[..], b""]);
    let past = Directives { start: 7, values: Vec::new() };
    let none = false.then(|| past.of(1)).into_iter().flatten().count();
    assert_eq!(none, 0);
}

struct GnuData {
    data: Option<Vec<u64>>,
}
impl GnuData {
    fn is_data(&self, key: u128) -> bool {
        self.data.as_ref().is_some_and(|data| data.binary_search(&(key as u64)).is_ok())
    }
}
#[test]
fn a_list_that_may_be_there_is_searched() {
    let names = GnuData { data: Some(vec![2, 5]) };
    assert!(names.is_data(5) && !names.is_data(4) && !GnuData { data: None }.is_data(5));
}

fn joined_words(words: &[&str]) -> Vec<String> {
    let mut left = words.iter().map(|word| word.to_string()).filter(|word| !word.is_empty()).peekable();
    let mut all: Vec<String> = Vec::new();
    while let Some(mut word) = left.next() {
        while left.peek().is_some_and(|next| next.starts_with('-')) {
            word.push_str(&left.next().unwrap());
        }
        all.push(word);
    }
    all
}
#[test]
fn looks_at_an_owned_item() {
    assert_eq!(joined_words(&["a", "-b", "", "-c", "d"]), ["a-b-c", "d"]);
    for width in [0, 2] {
        let made: Vec<u32> = (0..width).collect();
        let shown = (width > 0, &made);
        assert_eq!(shown, (width != 0, &if width == 0 { vec![] } else { [0, 1].iter().map(|&x| x).collect() }));
    }
}
