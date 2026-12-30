//! Cells that are filled once with a value that holds references.
use std::cell::{Cell, OnceCell};
use std::collections::{HashMap, HashSet};
use std::sync::{Arc, OnceLock};

/// The place of each word that is asked for, from a table that is made at the first question.
pub fn places(words: &[Vec<u8>], asked: &[&[u8]], runs: &Cell<u32>) -> Vec<Option<usize>> {
    let table = OnceCell::new();
    let place = |name: &[u8]| {
        table
            .get_or_init(|| {
                runs.set(runs.get() + 1);
                let mut table: HashMap<&[u8], usize> = HashMap::new();
                for (at, word) in words.iter().enumerate() {
                    table.entry(word).or_insert(at);
                }
                table
            })
            .get(name)
            .copied()
    };
    let mut out = Vec::new();
    for name in asked {
        out.push(if name.is_empty() { None } else { place(name) });
    }
    out
}

fn words(list: &[&str]) -> Vec<Vec<u8>> {
    list.iter().map(|w| w.as_bytes().to_vec()).collect()
}

#[test]
fn local() {
    let (list, runs) = (words(&["a", "bc", "a", "d"]), Cell::new(0));
    assert_eq!(places(&list, &[b""], &runs), [None]);
    assert_eq!(runs.get(), 0);
    assert_eq!(places(&list, &[b"d", b"", b"a", b"x", b"bc"], &runs), [Some(3), None, Some(0), None, Some(1)]);
    assert_eq!(runs.get(), 1);
}

pub fn set_local(first: &str, other: &str) -> (usize, bool, bool) {
    let cell: OnceLock<Vec<&str>> = OnceLock::new();
    let empty = cell.get().is_none();
    let good = cell.set(first.split(' ').collect()).is_ok();
    let bad = cell.set(vec![other]);
    let left = bad.map_or_else(|list| list.len(), |()| 100);
    (cell.get().map_or(0, |list| list.len()) * 10 + left, empty, good)
}

#[test]
fn set_twice() {
    assert_eq!(set_local("a b c", "d"), (31, true, true));
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Symbol<'a> {
    name: &'a [u8],
    at: u32,
}

/// A cell with each kind of value.
pub struct Table<'a> {
    data: &'a [u8],
    names: OnceLock<Option<HashSet<&'a [u8]>>>,
    symbols: OnceCell<Vec<Symbol<'a>>>,
    pairs: OnceCell<Option<Vec<(&'a [u8], u32)>>>,
    by_name: OnceCell<HashMap<&'a [u8], (u32, Symbol<'a>)>>,
    first: OnceCell<&'a [u8]>,
    title: OnceCell<Result<usize, String>>,
    runs: Cell<u32>,
}

impl<'a> Table<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Table {
            data,
            names: OnceLock::new(),
            symbols: OnceCell::new(),
            pairs: OnceCell::default(),
            by_name: OnceCell::new(),
            first: OnceCell::new(),
            title: OnceCell::new(),
            runs: Cell::new(0),
        }
    }

    fn ran(&self, n: u32) {
        self.runs.set(self.runs.get() + n);
    }

    pub fn has(&self, name: &[u8]) -> Option<bool> {
        let names = self.names.get_or_init(|| {
            self.ran(1);
            (self.data.len() > 1).then(|| self.data.split(|&b| b == 0).collect())
        });
        Some(names.as_ref()?.contains(name))
    }

    pub fn symbols(&self) -> &[Symbol<'a>] {
        self.symbols.get_or_init(|| {
            self.ran(10);
            let mut at = 0;
            let mut all = Vec::new();
            for name in self.data.split(|&b| b == 0) {
                all.push(Symbol { name, at });
                at += name.len() as u32 + 1;
            }
            all
        })
    }

    pub fn at(&self, name: &[u8]) -> Option<u32> {
        self.symbols().iter().find(|s| s.name == name).map(|s| s.at)
    }

    pub fn pair(&self, i: usize) -> Option<(usize, u32)> {
        let pairs = self.pairs.get_or_init(|| {
            self.ran(100);
            let symbols = self.symbols();
            (symbols.len() > 1).then(|| symbols.iter().map(|s| (s.name, s.at * 2)).collect())
        });
        let (name, at) = pairs.as_ref()?.get(i)?;
        Some((name.len(), *at))
    }

    pub fn look(&self) -> Option<usize> {
        self.symbols.get().map(|all| all.len())
    }

    pub fn entry(&self, name: &[u8]) -> Option<(u32, u32)> {
        let all = self.by_name.get_or_init(|| {
            let mut all = HashMap::new();
            for (at, name) in self.data.split(|&b| b == 0).enumerate() {
                all.insert(name, (at as u32, Symbol { name, at: name.len() as u32 * 3 }));
            }
            all
        });
        all.get(name).map(|(i, s)| (*i, s.at + s.name.len() as u32))
    }

    pub fn first(&self) -> usize {
        self.first.get_or_init(|| &self.data[..self.data.len() / 2]).len()
    }

    pub fn put(&self, name: &'a [u8]) -> bool {
        self.first.set(name).is_ok()
    }

    /// One that owns its value, beside the others.
    pub fn title(&self) -> usize {
        *self.title.get_or_init(|| Ok(self.symbols().len())).as_ref().unwrap()
    }
}

const DATA: &[u8] = b"ab\0c\0def\0ab";

#[test]
fn fields() {
    let t = Table::new(DATA);
    assert_eq!((t.look(), t.has(b"c"), t.has(b"x"), t.has(b"def")), (None, Some(true), Some(false), Some(true)));
    assert_eq!((t.at(b"def"), t.at(b"d"), t.at(b"ab"), t.look()), (Some(5), None, Some(0), Some(4)));
    assert_eq!((t.pair(2), t.pair(3), t.pair(4)), (Some((3, 10)), Some((2, 18)), None));
    assert_eq!((t.entry(b"ab"), t.entry(b"c"), t.entry(b"")), (Some((3, 8)), Some((1, 4)), None));
    assert_eq!((t.runs.get(), t.title()), (111, 4));
    let single = Table::new(b"a");
    assert_eq!((single.has(b"a"), single.has(b"a"), single.pair(0), single.pair(0)), (None, None, None, None));
    assert_eq!(single.runs.get(), 111);
}

#[test]
fn set_in_a_field() {
    let t = Table::new(DATA);
    assert_eq!((t.put(b"xyz"), t.put(b"w"), t.first()), (true, false, 3));
    let t = Table::new(DATA);
    assert_eq!((t.first(), t.put(b"w"), t.first()), (5, false, 5));
}

pub struct Titles<'a> {
    text: &'a str,
    titles: OnceCell<HashMap<&'a str, (&'a str, u32)>>,
    lines: OnceLock<Vec<(&'a str, usize)>>,
}
impl<'a> Titles<'a> {
    pub fn title(&self, key: &str) -> Option<(&'a str, u32)> {
        let split = || self.text.lines().filter_map(|l| l.split_once('=')).map(|(k, v)| (k, (v, v.len() as u32)));
        self.titles.get_or_init(|| split().collect()).get(key).copied()
    }
    pub fn longest(&self) -> &'a str {
        let lines = self.lines.get_or_init(|| self.text.lines().map(|l| (l, l.len())).collect());
        lines.iter().max_by_key(|l| l.1).map_or("", |l| l.0)
    }
}
#[test]
fn texts() {
    let text = String::from("a=x\nbb=yyy\nc");
    let t = Titles { text: &text, titles: OnceCell::new(), lines: OnceLock::new() };
    assert_eq!(t.title("bb"), Some(("yyy", 3)));
    assert_eq!(t.title("c"), None);
    assert_eq!(t.title("a"), Some(("x", 1)));
    for _ in 0..2 {
        assert_eq!(t.longest(), "bb=yyy");
    }
}

/// `Result`s, with a reference on either side.
pub struct Checked<'a> {
    text: &'a str,
    words: OnceLock<Result<Vec<Symbol<'a>>, String>>,
    count: OnceCell<Result<usize, &'a str>>,
}
impl<'a> Checked<'a> {
    pub fn word(&self, i: usize) -> Result<u32, String> {
        let words = self.words.get_or_init(|| {
            if self.text.len() > 9 {
                return Err(format!("{} is too long", self.text));
            }
            Ok(self.text.split(' ').map(|w| Symbol { name: w.as_bytes(), at: w.len() as u32 }).collect())
        });
        match words {
            Ok(words) => Ok(words.get(i).map_or(0, |w| w.at * 100 + u32::from(w.name[0]))),
            Err(error) => Err(error.clone()),
        }
    }
    pub fn count(&self) -> Result<usize, &'a str> {
        *self.count.get_or_init(|| self.text.strip_prefix('#').map_or(Ok(self.text.len()), Err))
    }
}
#[test]
fn results() {
    let new = |text| Checked { text, words: OnceLock::new(), count: OnceCell::new() };
    let (good, bad) = (new("ab cde"), new("#1234567890"));
    assert_eq!((good.word(1), good.word(0), good.word(2)), (Ok(399), Ok(297), Ok(0)));
    assert_eq!((bad.word(1), bad.word(0).is_err()), (Err("#1234567890 is too long".to_string()), true));
    assert_eq!(good.count(), Ok(6));
    assert_eq!(bad.count(), Err("1234567890"));
    assert_eq!(bad.count(), Err("1234567890"));
}

/// References to structs with references.
pub struct Records<'a> {
    symbols: Vec<Symbol<'a>>,
    by_name: OnceLock<HashMap<&'a [u8], &'a Symbol<'a>>>,
    long: OnceCell<Vec<&'a Symbol<'a>>>,
}
impl<'a> Records<'a> {
    pub fn find(&'a self, name: &[u8]) -> Option<(&'a [u8], u32)> {
        let map = self.by_name.get_or_init(|| self.symbols.iter().map(|s| (s.name, s)).collect());
        map.get(name).map(|s| (s.name, s.at))
    }
    pub fn known(&self) -> Option<usize> {
        self.by_name.get().map(|map| map.len())
    }
    pub fn long(&'a self) -> u32 {
        let long = self.long.get_or_init(|| self.symbols.iter().filter(|s| s.name.len() > 2).collect());
        long.iter().map(|s| s.at * s.name.len() as u32).sum()
    }
}
#[test]
fn records() {
    let symbols =
        [("ab", 1), ("cde", 2), ("ab", 3), ("fghi", 4)].map(|(name, at)| Symbol { name: name.as_bytes(), at });
    let table = Records { symbols: symbols.to_vec(), by_name: OnceLock::new(), long: OnceCell::new() };
    assert_eq!(table.known(), None);
    assert_eq!(table.find(b"ab"), Some((&b"ab"[..], 3)));
    assert_eq!((table.find(b"cde"), table.find(b"x")), (Some((&b"cde"[..], 2)), None));
    assert_eq!((table.known(), table.long(), table.long()), (Some(3), 22, 22));
}

/// A cell that looks before it fills, as Bald's own are.
pub struct Once<T>(OnceLock<T>);
impl<T> Once<T> {
    pub fn get_or_init(&self, init: impl FnOnce() -> T) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        self.0.get_or_init(|| init())
    }
    /// The value that is stored first stays.
    pub fn race(&self, init: impl FnOnce(&Self) -> T) -> &T {
        if let Some(value) = self.0.get() {
            return value;
        }
        let value = init(self);
        let _ = self.0.set(value);
        self.0.get().expect("a value was just stored")
    }
}
pub struct Looked<'a> {
    text: &'a str,
    owned: Once<Vec<usize>>,
    lent: Once<Vec<&'a str>>,
    raced: Once<HashMap<&'a str, usize>>,
    runs: Cell<u32>,
}
impl<'a> Looked<'a> {
    fn owned(&self) -> &[usize] {
        self.owned.get_or_init(|| {
            self.runs.set(self.runs.get() + 1);
            self.text.split(' ').map(|w| w.len()).collect()
        })
    }
    pub fn length(&self, i: usize) -> Option<usize> {
        let lengths = self.owned();
        lengths.get(i).copied()
    }
    pub fn word(&self, i: usize) -> Option<usize> {
        let words = self.lent.get_or_init(|| {
            self.runs.set(self.runs.get() + 10);
            self.text.split(' ').collect()
        });
        words.get(i).map(|w| w.len() + 100)
    }
    pub fn place(&self, word: &str) -> Option<usize> {
        let places = self.raced.race(|_| {
            self.runs.set(self.runs.get() + 100);
            self.text.split(' ').enumerate().map(|(i, w)| (w, i)).collect()
        });
        places.get(word).copied()
    }
    pub fn first(&self) -> usize {
        let owned = self.owned.race(|cell| {
            let _ = cell.0.set(vec![5]);
            vec![6]
        });
        owned[0]
    }
}
#[test]
fn looked_at_first() {
    let new = || Looked {
        text: "a bcd ef",
        owned: Once(OnceLock::new()),
        lent: Once(OnceLock::new()),
        raced: Once(OnceLock::new()),
        runs: Cell::new(0),
    };
    let l = new();
    assert_eq!((l.length(1), l.length(3), l.length(0)), (Some(3), None, Some(1)));
    assert_eq!((l.word(1), l.word(3), l.word(2)), (Some(103), None, Some(102)));
    assert_eq!((l.place("ef"), l.place("x"), l.place("a")), (Some(2), None, Some(0)));
    assert_eq!((l.first(), l.runs.get()), (1, 111));
    let l = new();
    assert_eq!((l.first(), l.first(), l.length(0), l.runs.get()), (5, 5, Some(5), 0));
}

#[test]
#[should_panic(expected = "reentrant init")]
fn in_itself() {
    let cell: OnceCell<Vec<&str>> = OnceCell::new();
    fn fill<'a>(cell: &OnceCell<Vec<&'a str>>, text: &'a str) -> usize {
        cell.get_or_init(|| {
            let _ = cell.set(vec![text, text]);
            vec![text]
        })
        .len()
    }
    assert_eq!(fill(&cell, "a"), 1);
}

// Refused.
pub fn looks_into_itself(text: &str) -> usize {
    let cell: OnceCell<Vec<&str>> = OnceCell::new();
    let list = cell.get_or_init(|| if cell.get().is_some() { Vec::new() } else { vec![text] });
    list.len()
}
pub struct Groups<'a> {
    groups: OnceCell<HashMap<usize, Vec<&'a [u8]>>>,
}
impl<'a> Groups<'a> {
    pub fn count(&self) -> usize {
        self.groups.get().map_or(0, |g| g.len())
    }
}
pub struct Names<'a> {
    names: OnceLock<Option<Arc<Vec<&'a [u8]>>>>,
}
impl<'a> Names<'a> {
    pub fn names(&self) -> bool {
        self.names.get().is_some()
    }
}

/// Small arrays of what refers to something, in a cell.
pub struct FewSets<'a> {
    added: &'a [Vec<u8>],
    other: &'a [Vec<u8>],
    made: Cell<u32>,
    all: OnceCell<[HashSet<&'a [u8]>; 2]>,
    ends: OnceCell<Ends<'a>>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Ends<'a> {
    pair: [&'a [u8]; 2],
    maybe: [Option<&'a str>; 3],
}
impl<'a> FewSets<'a> {
    pub fn has(&self, name: &[u8]) -> bool {
        let sets = || {
            self.made.set(self.made.get() + 1);
            [self.added.iter().map(Vec::as_slice).collect(), self.other.iter().map(Vec::as_slice).collect()]
        };
        self.all.get_or_init(sets).iter().any(|names| names.contains(name))
    }
    pub fn known(&self) -> Option<usize> {
        self.all.get().map(|[a, b]| a.len() * 10 + b.len())
    }
    pub fn ends(&self) -> &Ends<'a> {
        self.ends.get_or_init(|| Ends { pair: [&self.added[0], &self.other[1]], maybe: [None, Some("x"), None] })
    }
}
#[test]
fn small_arrays() {
    let (a, b) = (vec![b"a".to_vec()], vec![b"b".to_vec(), b"cc".to_vec()]);
    let names = FewSets { added: &a, other: &b, made: Cell::new(0), all: OnceCell::new(), ends: OnceCell::new() };
    assert_eq!(names.known(), None);
    assert_eq!([&b"a"[..], b"b", b"cc", b"c"].map(|x| names.has(x)), [true, true, true, false]);
    assert_eq!((names.known(), names.made.get()), (Some(12), 1));
    assert_eq!(names.ends().pair, [&b"a"[..], b"cc"]);
    assert_eq!(names.ends().maybe[1], Some("x"));
}
