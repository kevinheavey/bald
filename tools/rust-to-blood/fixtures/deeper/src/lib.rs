//! Structs with a `&mut` field inside other values that a function takes, and
//! such fields taken out by a pattern.

#[derive(Default, Debug, PartialEq)]
struct Log {
    seen: Vec<u32>,
    total: u32,
}

struct Writer<'a> {
    log: &'a mut Log,
    step: u32,
}

impl Writer<'_> {
    fn put(&mut self, x: u32) -> bool {
        self.log.seen.push(x);
        self.log.total += x * self.step;
        self.step += 1;
        self.log.total > 20
    }
    fn total(&self) -> u32 {
        self.log.total * 10 + self.step
    }
}

enum Found<L> {
    Nothing,
    One(u8, L),
    Named { first: [u8; 2], of: L },
}

trait Library {
    fn read(&mut self) -> Option<u32>;
}

impl Library for Writer<'_> {
    fn read(&mut self) -> Option<u32> {
        if self.put(5) { None } else { Some(self.total()) }
    }
}

/// Its `&mut` is behind another, in an enum.
fn takes<L: Library>(wanted: u8, found: &mut Found<L>) -> Option<u32> {
    match found {
        Found::Nothing => Some(0),
        Found::One(first, of) => {
            *first += 1;
            if *first == wanted { of.read() } else { None }
        }
        Found::Named { first, of } => {
            first[0] = wanted;
            again(of)
        }
    }
}

fn again<L: Library>(of: &mut L) -> Option<u32> {
    of.read()?;
    of.read()
}

struct Pair<'a> {
    writer: Writer<'a>,
    marks: Marks<'a>,
    count: usize,
}

struct Marks<'a> {
    words: &'a mut [u64],
    ends: &'a mut Vec<usize>,
}

impl Marks<'_> {
    fn mark(&mut self, at: usize) {
        self.words[at / 64] |= 1 << (at % 64);
    }
}

trait Sink {
    fn begin(&mut self);
    fn edge(&mut self, edge: u32);
    fn many(&mut self, edges: &[u32]) {
        for &e in edges {
            self.edge(e);
        }
    }
}

impl Sink for Pair<'_> {
    fn begin(&mut self) {
        self.count += 1;
        self.marks.ends.push(self.writer.log.seen.len());
    }
    fn edge(&mut self, edge: u32) {
        self.marks.mark(edge as usize);
        self.writer.put(edge);
    }
}

fn scan<S: Sink>(sink: &mut S, rounds: u32) -> u32 {
    for i in 0..rounds {
        sink.begin();
        sink.many(&[i, i + 64]);
        if i == 3 {
            return i;
        }
    }
    rounds
}

/// Only looks.
fn sum(pair: &Pair<'_>) -> usize {
    pair.count * 1000 + pair.marks.ends.len() * 100 + pair.marks.words.len() * 10 + pair.writer.log.seen.len()
}

/// A tuple with one, given away.
fn beside((n, mut writer): (u32, Writer<'_>)) -> u32 {
    writer.put(n);
    writer.total()
}

struct Request<'a, 'l> {
    out: &'a mut [u8],
    names: &'l [&'l str],
    sizes: &'a mut Vec<usize>,
    end: &'a mut Option<u64>,
    log: &'a mut Log,
    shift: usize,
}

fn fill(request: Request<'_, '_>) -> usize {
    let Request { mut out, names, sizes, end, log: Log { seen, total }, shift } = request;
    let whole = out.len();
    for name in names {
        let Some(part) = out.split_off_mut(..name.len() + shift) else {
            *end = Some(whole as u64);
            return sizes.len();
        };
        part[..name.len()].copy_from_slice(name.as_bytes());
        sizes.push(name.len());
        seen.push(part.len() as u32);
        *total += 1;
    }
    out.fill(b'.');
    sizes.len() + 100
}

/// The pattern looks through a reference.
fn again_through(request: &mut Request<'_, '_>) {
    let Request { sizes, shift, end, .. } = request;
    sizes.push(*shift);
    *shift += 1;
    **end = Some(9);
}

fn look(request: &Request<'_, '_>) -> usize {
    let Request { out, sizes, .. } = request;
    out.len() * 10 + sizes.len()
}

#[test]
fn in_an_enum() {
    let mut log = Log::default();
    let mut found = Found::One(7, Writer { log: &mut log, step: 2 });
    assert_eq!(takes(8, &mut found), Some(103));
    assert_eq!(takes(8, &mut found), None);
    assert_eq!(takes(10, &mut found), None);
    assert_eq!(log, Log { seen: vec![5, 5], total: 25 });
}

#[test]
fn in_a_named_variant() {
    let mut log = Log::default();
    let mut found = Found::Named { first: [1, 2], of: Writer { log: &mut log, step: 1 } };
    assert_eq!(takes(4, &mut found), Some(153));
    let Found::Named { first, .. } = &found else { panic!() };
    assert_eq!(first, &[4, 2]);
    assert_eq!(log.seen, [5, 5]);
}

#[test]
fn nothing_there() {
    let mut log = Log::default();
    let mut found = if log.seen.is_empty() { Found::Nothing } else { Found::One(1, Writer { log: &mut log, step: 1 }) };
    assert_eq!(takes(4, &mut found), Some(0));
}

#[test]
fn two_in_a_struct() {
    let (mut log, mut words, mut ends) = (Log::default(), vec![0u64; 2], Vec::new());
    let mut pair = Pair {
        writer: Writer { log: &mut log, step: 1 },
        marks: Marks { words: &mut words, ends: &mut ends },
        count: 0,
    };
    assert_eq!(scan(&mut pair, 2), 2);
    assert_eq!(sum(&pair), 2224);
    assert_eq!(scan(&mut pair, 9), 3);
    pair.count = 0;
    assert_eq!(sum(&pair), 632);
    assert_eq!(words, [15, 15]);
    assert_eq!(ends, [0, 2, 4, 6, 8, 10]);
    assert_eq!(log.total, 2817);
}

#[test]
fn in_a_tuple() {
    let mut log = Log::default();
    assert_eq!(beside((4, Writer { log: &mut log, step: 3 })), 124);
    assert_eq!(log.total, 12);
}

#[test]
fn by_a_pattern() {
    let mut out = [0u8; 12];
    let (mut sizes, mut end, mut log) = (vec![1], None, Log::default());
    let names = ["ab", "cde"];
    let n = fill(Request { out: &mut out, names: &names, sizes: &mut sizes, end: &mut end, log: &mut log, shift: 1 });
    assert_eq!((n, end), (103, None));
    assert_eq!(&out, b"ab\0cde\0.....");
    assert_eq!(sizes, [1, 2, 3]);
    assert_eq!(log, Log { seen: vec![3, 4], total: 2 });
    let mut request =
        Request { out: &mut out[..4], names: &names, sizes: &mut sizes, end: &mut end, log: &mut log, shift: 0 };
    again_through(&mut request);
    assert_eq!(look(&request), 44);
    assert_eq!(request.shift, 1);
    assert_eq!(fill(request), 5);
    assert_eq!(end, Some(4));
    assert_eq!(sizes, [1, 2, 3, 0, 2]);
}

#[test]
#[should_panic(expected = "index out of bounds")]
fn a_mark_outside() {
    let (mut log, mut words, mut ends) = (Log::default(), vec![0u64; 1], Vec::new());
    let mut pair = Pair {
        writer: Writer { log: &mut log, step: 1 },
        marks: Marks { words: &mut words, ends: &mut ends },
        count: 0,
    };
    scan(&mut pair, 1);
}
