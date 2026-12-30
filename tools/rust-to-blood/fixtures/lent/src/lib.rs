//! A `&mut` that `let else` takes out of an enum, or that a `match` or `if`
//! chooses. Every write must reach the original, on every way out.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Flags {
    a: u32,
    b: u32,
    c: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Train(Flags),
    Off,
}

#[derive(Debug, PartialEq, Eq)]
enum Owned {
    List(Vec<u32>),
    Text(String),
}

struct Options {
    mode: Mode,
    seen: [bool; 2],
}

/// The loop is left with `continue`, `break`, `return` and at its end.
fn parse(options: &mut Options, words: &[&str]) -> Result<u32, &'static str> {
    let mut turns = 0;
    for &word in words {
        turns += 1;
        if word == "off" {
            options.mode = Mode::Off;
            continue;
        }
        let Mode::Train(ref mut flags) = options.mode else { return Err("off") };
        let (index, field, value) = match word {
            "a" => (0, &mut flags.a, 1),
            "a2" => (0, &mut flags.a, 2),
            "b" => (1, &mut flags.b, 3),
            "stop" => break,
            _ => return Err("word"),
        };
        if options.seen[index] && *field != value {
            *field = 99;
            return Err("conflict");
        }
        options.seen[index] = true;
        *field = value;
        if value == 3 {
            continue;
        }
        *field += 10;
    }
    Ok(turns)
}

fn start() -> Options {
    Options { mode: Mode::Train(Flags { a: 7, b: 8, c: 9 }), seen: [false; 2] }
}

#[test]
fn writes_reach_the_enum() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["a", "b"]), Ok(2));
    assert_eq!(options.mode, Mode::Train(Flags { a: 11, b: 3, c: 9 }));
    assert_eq!(options.seen, [true, true]);
}

#[test]
fn an_early_return_keeps_the_last_write() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["a", "a2", "b"]), Err("conflict"));
    assert_eq!(options.mode, Mode::Train(Flags { a: 99, b: 8, c: 9 }));
}

#[test]
fn other_ways_out_change_nothing() {
    let mut options = start();
    assert_eq!(parse(&mut options, &["stop", "a"]), Ok(1));
    assert_eq!(parse(&mut options, &["x"]), Err("word"));
    assert_eq!(options.mode, Mode::Train(Flags { a: 7, b: 8, c: 9 }));
    assert_eq!(parse(&mut options, &["off", "a"]), Err("off"));
    assert_eq!(options.mode, Mode::Off);
}

/// The value is moved out, and comes back whichever arm runs.
fn append(value: &mut Owned, n: u32) -> usize {
    let Owned::List(list) = value else { return 1000 };
    list.push(n);
    if n == 0 {
        return list.len();
    }
    list.push(n + 1);
    list.len()
}

#[test]
fn an_owned_value_comes_back() {
    let mut value = Owned::List(vec![5]);
    assert_eq!((append(&mut value, 1), append(&mut value, 0)), (3, 4));
    assert_eq!(value, Owned::List(vec![5, 1, 2, 0]));
    let mut value = Owned::Text("t".into());
    assert_eq!(append(&mut value, 1), 1000);
    assert_eq!(value, Owned::Text("t".into()));
}

fn bump(slot: &mut Option<u32>) -> bool {
    let Some(n) = slot else { return false };
    *n += 1;
    *n *= 2;
    true
}

#[test]
fn an_option_is_changed_in_place() {
    let (mut some, mut none) = (Some(4), None);
    assert!(bump(&mut some) && !bump(&mut none));
    assert_eq!((some, none), (Some(10), None));
}

/// The original can be read again once the chosen `&mut` is out of scope.
fn choose(flags: &mut Flags, first: bool) -> u32 {
    {
        let field = if first { &mut flags.a } else { &mut flags.b };
        *field += 1;
        *field *= 3;
    }
    flags.a * 100 + flags.b
}

#[test]
fn a_chosen_place_is_written() {
    let mut flags = Flags { a: 1, b: 2, c: 3 };
    assert_eq!(choose(&mut flags, true), 602);
    assert_eq!(choose(&mut flags, false), 609);
    assert_eq!(flags, Flags { a: 6, b: 9, c: 3 });
}

struct Tables {
    one: Vec<u32>,
    two: Vec<u32>,
}

/// The place is chosen among values that are not `Copy`.
fn push(tables: &mut Tables, second: bool, n: u32) -> usize {
    let table = if second { &mut tables.two } else { &mut tables.one };
    if n == 0 {
        return table.len();
    }
    table.push(n);
    table.len()
}

#[test]
fn an_owned_place_is_chosen() {
    let mut tables = Tables { one: vec![1], two: Vec::new() };
    let lengths = [push(&mut tables, true, 5), push(&mut tables, true, 6), push(&mut tables, false, 7)];
    assert_eq!((lengths, push(&mut tables, true, 0)), ([1, 2, 2], 2));
    assert_eq!((tables.one, tables.two), (vec![1, 7], vec![5, 6]));
}

struct Rows {
    items: Vec<u32>,
    starts: Vec<usize>,
}

impl Rows {
    fn row_mut(&mut self, row: usize) -> &mut [u32] {
        let range = self.starts[row]..self.starts[row + 1];
        &mut self.items[range]
    }
    fn get_mut(&mut self, row: usize) -> Option<&mut [u32]> {
        if row + 1 < self.starts.len() { Some(self.row_mut(row)) } else { None }
    }
    fn last_of(&mut self, row: usize) -> Option<&mut u32> {
        self.items.get_mut(row * 2 + 1)
    }
    fn bump(&mut self, row: usize) -> Option<u32> {
        let item = self.last_of(row)?;
        *item += 1;
        Some(*item)
    }
}

fn rows() -> Rows {
    Rows { items: vec![1, 2, 3, 4], starts: vec![0, 3, 4] }
}

#[test]
fn a_function_finds_the_place() {
    let mut rows = rows();
    if let Some(row) = rows.get_mut(0) {
        row[2] = 30;
    }
    if let Some(row) = rows.get_mut(1)
        && let Some(item) = row.get_mut(0)
    {
        *item *= 2;
    }
    assert!(rows.get_mut(2).is_none());
    assert_eq!((rows.bump(0), rows.bump(1), rows.bump(2)), (Some(3), Some(9), None));
    rows.get_mut(0).unwrap()[0] = 7;
    assert_eq!(rows.items, [7, 3, 30, 9]);
}

#[test]
#[should_panic(expected = "called `Option::unwrap()` on a `None` value")]
fn a_missing_place_panics() {
    rows().get_mut(5).unwrap()[0] = 1;
}

/// Merge touching ranges, as the arms of a `match` on a lookup.
fn merge(ranges: &[(u32, u32)]) -> Vec<(u32, u32)> {
    let mut merged: Vec<(u32, u32)> = Vec::new();
    for &(start, end) in ranges {
        match merged.last_mut() {
            Some(last) if start <= last.1 => last.1 = last.1.max(end),
            _ => merged.push((start, end)),
        }
    }
    merged
}

#[test]
fn a_guard_looks_at_what_was_found() {
    assert_eq!(merge(&[(0, 2), (1, 5), (3, 4), (6, 7), (7, 9)]), [(0, 5), (6, 9)]);
    assert_eq!(merge(&[]), []);
}

fn store(bytes: &mut [u8], at: usize, value: u8, calls: &mut u32) -> Result<u8, String> {
    let part = bytes.get_mut(at..at + 2).ok_or_else(|| {
        *calls += 1;
        format!("no {at}")
    })?;
    part[1] = value;
    let first = bytes.first_mut().ok_or(String::new())?;
    *first += 1;
    Ok(*first)
}

#[test]
fn a_missing_place_is_an_error() {
    let (mut bytes, mut calls) = ([1, 2, 3], 0);
    assert_eq!(store(&mut bytes, 1, 9, &mut calls), Ok(2));
    assert_eq!((bytes, calls), ([2, 2, 9], 0));
    assert_eq!(store(&mut bytes, 2, 9, &mut calls), Err("no 2".to_owned()));
    assert_eq!((bytes, calls), ([2, 2, 9], 1));
}

struct Marks {
    seen: Option<Vec<bool>>,
    count: Option<u32>,
}

fn clear(marks: &mut Marks, at: usize) -> bool {
    marks.seen.as_mut().is_some_and(|seen| std::mem::replace(&mut seen[at], false))
}

#[test]
fn is_some_and_can_write() {
    let mut marks = Marks { seen: Some(vec![true, false]), count: Some(1) };
    assert_eq!((clear(&mut marks, 0), clear(&mut marks, 0), clear(&mut marks, 1)), (true, false, false));
    let two = |marks: &mut Marks| {
        marks.count.as_mut().is_some_and(|n| {
            *n += 1;
            *n == 2
        })
    };
    assert_eq!((two(&mut marks), two(&mut marks)), (true, false));
    assert_eq!((marks.seen.clone().unwrap(), marks.count), (vec![false, false], Some(3)));
    marks = Marks { seen: None, count: None };
    assert!(!clear(&mut marks, 0) && !two(&mut marks));
    let mut items = [1, 2];
    assert!(items.last_mut().is_some_and(|n| std::mem::replace(n, 8) == 2));
    assert_eq!(items, [1, 8]);
}

struct Named<'a>(Option<(&'a str, Vec<u8>)>);

impl Named<'_> {
    fn take(&mut self, name: &str) -> Option<Vec<u8>> {
        self.0.take_if(|(own, _)| *own == name).map(|(_, bytes)| bytes)
    }
}

#[test]
fn take_if_takes_once() {
    let mut named = Named(Some(("a", vec![1, 2])));
    assert_eq!(named.take("b"), None);
    assert!(named.0.is_some());
    assert_eq!(named.take("a"), Some(vec![1, 2]));
    assert_eq!((named.take("a"), named.0.is_none()), (None, true));
}

struct Reader {
    bytes: Vec<u8>,
    pos: usize,
}

struct Steps {
    step: fn(&mut Reader, u32) -> Option<u32>,
    reset: fn(&mut Reader),
}

fn slow(reader: &mut Reader, by: u32) -> Option<u32> {
    reader.pos += 100;
    by.checked_sub(1)
}

/// A closure lends one field and changes another.
fn read<R>(reader: &mut R, parts: impl FnOnce(&mut R) -> (u8, &mut usize), other: fn(&mut R) -> u8) -> u8 {
    let (byte, pos) = parts(reader);
    if byte < 5 {
        *pos += 1;
        return byte;
    }
    other(reader)
}

fn far(reader: &mut Reader) -> u8 {
    reader.pos += 10;
    0
}

#[test]
fn a_closure_lends_a_field() {
    let mut reader = Reader { bytes: vec![1, 9], pos: 0 };
    let mut next = || read(&mut reader, |r| (r.bytes[r.pos], &mut r.pos), far);
    assert_eq!((next(), next()), (1, 0));
    assert_eq!(reader.pos, 11);
}

#[test]
fn a_function_pointer_changes_its_argument() {
    let mut reader = Reader { bytes: vec![], pos: 1 };
    let steps = Steps { step: slow, reset: |r| r.pos = 0 };
    assert_eq!(((steps.step)(&mut reader, 0), (steps.step)(&mut reader, 5)), (None, Some(4)));
    assert_eq!(reader.pos, 201);
    (steps.reset)(&mut reader);
    assert_eq!((reader.pos, reader.bytes.len()), (0, 0));
}

struct Beside<'a>(Vec<u8>, Option<(&'a str, Vec<u8>)>);

impl Beside<'_> {
    /// The result has the type of what the reference is in, but not the reference.
    fn next(&mut self, name: &str) -> Option<Self> {
        self.1.take_if(|(own, _)| *own == name).map(|(_, bytes)| Self(bytes, None))
    }
}

#[test]
fn take_if_makes_another_of_its_kind() {
    let wrap = |n: usize| {
        let text = |t: &str| format!("<{t}>");
        text(&format!("{n}"))
    };
    let mut first = Beside(vec![1], Some(("b", vec![2, 3])));
    assert!(first.next(&wrap(1)).is_none());
    let second = first.next("b").unwrap();
    assert_eq!((second.0, second.1.is_none(), first.1.is_none(), first.0), (vec![2, 3], true, true, vec![1]));
    assert_eq!(wrap(7), "<7>");
}

#[derive(Default)]
struct Header {
    head: [u8; 8],
    tail: [u8; 4],
    used: usize,
}

impl Header {
    /// Fill the two parts from any number of pieces.
    fn feed(&mut self, mut bytes: &[u8]) -> bool {
        while !bytes.is_empty() {
            if self.used == 12 {
                return false;
            }
            let target = if self.used < 8 { &mut self.head[self.used..] } else { &mut self.tail[self.used - 8..] };
            let n = target.len().min(bytes.len());
            target[..n].copy_from_slice(&bytes[..n]);
            self.used += n;
            bytes = &bytes[n..];
        }
        true
    }
}

#[test]
fn chosen_slice() {
    for size in [1, 3, 5, 20] {
        let mut header = Header::default();
        let bytes: Vec<u8> = (1..13).collect();
        for part in bytes.chunks(size) {
            assert!(header.feed(part));
        }
        assert_eq!((header.head, header.tail), ([1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12]));
        assert!(!header.feed(&[1]) && header.feed(&[]));
    }
}

/// Insert each item into a binary tree of indices.
fn tree(items: &[u32]) -> Vec<(usize, usize)> {
    let mut children = vec![(9, 9); items.len()];
    for i in 1..items.len() {
        let mut node = 0;
        loop {
            let less = items[i] < items[node];
            let next = if less { &mut children[node].0 } else { &mut children[node].1 };
            if *next == 9 {
                *next = i;
                break;
            }
            node = *next;
        }
    }
    children
}

#[test]
fn chosen_item() {
    assert_eq!(tree(&[5, 3, 8, 4, 1]), [(1, 2), (4, 3), (9, 9), (9, 9), (9, 9)]);
}

struct Grid {
    rows: Vec<Vec<i32>>,
}

impl Grid {
    fn cell(&mut self, row: usize, at: usize) -> Option<&mut i32> {
        self.rows.get_mut(row)?.get_mut(at)
    }
}

#[test]
fn looked_up_twice() {
    let mut grid = Grid { rows: vec![vec![1, 2], vec![]] };
    let mut seen = Vec::new();
    for (row, at) in [(0, 1), (1, 0), (2, 0)] {
        if let Some(cell) = grid.cell(row, at) {
            *cell += 10;
            seen.push(*cell);
        } else {
            seen.push(-1);
        }
    }
    assert_eq!((seen, grid.rows), (vec![12, -1, -1], vec![vec![1, 12], vec![]]));
}
