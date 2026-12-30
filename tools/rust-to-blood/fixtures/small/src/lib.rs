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
