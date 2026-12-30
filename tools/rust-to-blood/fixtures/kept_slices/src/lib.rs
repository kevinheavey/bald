#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Rela {
    offset: u64,
    addend: i64,
}
#[derive(Clone, Copy)]
pub struct Small(u32);
impl Small {
    fn decode(self) -> Rela {
        Rela { offset: u64::from(self.0 >> 8), addend: i64::from(self.0 & 255) }
    }
}
#[derive(Clone)]
pub enum Iter<'a> {
    Full(std::slice::Iter<'a, Rela>),
    Compact(std::slice::Iter<'a, Small>),
}
impl Iterator for Iter<'_> {
    type Item = Rela;
    fn next(&mut self) -> Option<Rela> {
        match self {
            Self::Full(rows) => rows.next().copied(),
            Self::Compact(rows) => rows.next().map(|row| row.decode()),
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len();
        (len, Some(len))
    }
    fn nth(&mut self, n: usize) -> Option<Rela> {
        match self {
            Self::Full(rows) => rows.nth(n).copied(),
            Self::Compact(rows) => rows.nth(n).map(|row| row.decode()),
        }
    }
    fn last(self) -> Option<Rela> {
        match self {
            Self::Full(rows) => rows.last().copied(),
            Self::Compact(rows) => rows.last().map(|row| row.decode()),
        }
    }
    fn fold<B, F: FnMut(B, Rela) -> B>(self, init: B, f: F) -> B {
        match self {
            Self::Full(rows) => rows.copied().fold(init, f),
            Self::Compact(rows) => rows.map(|row| row.decode()).fold(init, f),
        }
    }
}
impl DoubleEndedIterator for Iter<'_> {
    fn next_back(&mut self) -> Option<Rela> {
        match self {
            Self::Full(rows) => rows.next_back().copied(),
            Self::Compact(rows) => rows.next_back().map(|row| row.decode()),
        }
    }
}
impl ExactSizeIterator for Iter<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Full(rows) => rows.len(),
            Self::Compact(rows) => rows.len(),
        }
    }
}
fn rows() -> ([Rela; 3], [Small; 3]) {
    (
        [Rela { offset: 1, addend: 2 }, Rela { offset: 3, addend: 4 }, Rela { offset: 5, addend: 6 }],
        [Small(258), Small(772), Small(1286)],
    )
}
#[test]
fn both_kinds_give_the_same() {
    let (full, compact) = rows();
    for one in [Iter::Full(full.iter()), Iter::Compact(compact.iter())] {
        let mut it = one.clone();
        assert_eq!((it.len(), it.next()), (3, Some(full[0])));
        assert_eq!((it.next_back(), it.len()), (Some(full[2]), 1));
        assert_eq!((it.next(), it.next(), it.next_back()), (Some(full[1]), None, None));
        let mut it = one.clone();
        assert_eq!((it.nth(1), it.nth(1), it.len()), (Some(full[1]), None, 0));
        assert_eq!(one.clone().last(), Some(full[2]));
        assert_eq!(one.clone().fold(0, |sum, row| sum * 10 + row.offset), 135);
        assert_eq!(one.collect::<Vec<_>>(), full);
    }
}

struct Active<'a> {
    left: std::slice::Iter<'a, u32>,
    seen: usize,
}
impl<'a> Active<'a> {
    fn new(items: &'a [u32]) -> Self {
        let mut left = items.iter();
        left.next();
        Active { left, seen: 0 }
    }
    fn step(&mut self) -> Option<u32> {
        let next = *self.left.next()?;
        self.seen += 1;
        Some(next)
    }
}
#[test]
fn in_a_struct() {
    let mut active = Active::new(&[9, 7, 5, 3]);
    assert_eq!((active.step(), active.left.len()), (Some(7), 2));
    let rest: Vec<u32> = active.left.by_ref().copied().collect();
    assert_eq!((rest, active.step(), active.seen), (vec![5, 3], None, 1));
}

#[derive(Clone, Copy)]
enum Rows<'a> {
    Full(&'a [Rela]),
    Compact(&'a [Small]),
}
impl<'a> Rows<'a> {
    fn iter(self) -> Iter<'a> {
        match self {
            Rows::Full(rows) => Iter::Full(rows.iter()),
            Rows::Compact(rows) => Iter::Compact(rows.iter()),
        }
    }
    fn is_sorted_by_key<K: Ord>(self, mut key: impl FnMut(&Rela) -> K) -> bool {
        self.iter().is_sorted_by_key(|row| key(&row))
    }
    fn in_order<'s>(self, scratch: &'s mut Vec<Rela>) -> Rows<'s>
    where
        'a: 's,
    {
        if self.is_sorted_by_key(|row| row.offset) {
            return self;
        }
        self.sorted(scratch)
    }
    fn sorted<'s>(self, scratch: &'s mut Vec<Rela>) -> Rows<'s>
    where
        'a: 's,
    {
        scratch.extend(self.iter());
        scratch.sort_by_key(|row| row.offset);
        Rows::Full(scratch)
    }
}
#[test]
fn a_table_or_a_sorted_copy() {
    let (mut full, compact) = rows();
    let mut scratch = Vec::new();
    let same = Rows::Compact(&compact).in_order(&mut scratch);
    assert_eq!(same.iter().map(|row| row.offset).collect::<Vec<_>>(), [1, 3, 5]);
    assert!(matches!(same, Rows::Compact(_)));
    full.swap(0, 2);
    let mut other = Vec::new();
    let sorted = Rows::Full(&full).in_order(&mut other);
    assert_eq!(sorted.iter().map(|row| row.offset).collect::<Vec<_>>(), [1, 3, 5]);
    assert_eq!(full[0].offset, 5);
}

struct File<'a> {
    rows: &'a [Rela],
    name: String,
}
fn file<'a>(rows: &'a [Rela; 1], name: &'a str) -> File<'a> {
    let name = name.to_owned();
    File { rows, name }
}
#[test]
fn an_array_as_a_slice_in_a_field() {
    let lists = [1, 2].map(|offset| [Rela { offset, addend: 0 }]);
    let (a, b) = (file(&lists[0], "a"), file(&lists[1], "b"));
    assert_eq!((a.rows.len(), b.rows[0].offset, a.name + &b.name), (1, 2, "ab".to_owned()));
}

struct Cursor<'a, I> {
    rest: I,
    value: Option<&'a str>,
}
impl<'a, I: Iterator<Item = &'a str>> Cursor<'a, I> {
    fn new(rest: I) -> Self {
        Self { rest, value: None }
    }
    fn split(&mut self, word: &'a str) -> &'a str {
        if word == "-undefined" {
            let Some(value) = self.rest.next() else { return word };
            self.value = Some(value);
            return "--undefined";
        }
        let Some((head, value)) = word.split_once('=') else { return word };
        self.value = Some(value);
        head
    }
}
impl<'a, I: Iterator<Item = &'a str>> Iterator for Cursor<'a, I> {
    type Item = &'a str;
    fn next(&mut self) -> Option<&'a str> {
        if let Some(value) = self.value.take() { Some(value) } else { self.rest.next() }
    }
}
#[test]
fn any_iterator_in_a_struct() {
    let mut words = Cursor::new(["warning", "-pie"].into_iter());
    assert_eq!(words.split("-undefined"), "--undefined");
    assert_eq!(words.next(), Some("warning"));
    assert_eq!(words.split("a=b"), "a");
    assert_eq!(words.collect::<Vec<_>>(), ["b", "-pie"]);
    let mut none = Cursor::new(std::iter::empty());
    assert_eq!((none.split("-undefined"), none.next()), ("-undefined", None));
    let list = vec!["x", "y"];
    let mut copied = Cursor::new(list.iter().copied());
    assert_eq!((copied.split("z=1"), copied.next(), copied.next()), ("z", Some("1"), Some("x")));
    assert_eq!(copied.collect::<Vec<_>>(), ["y"]);
}

struct Pairs<'a> {
    words: &'a [&'a str],
    at: usize,
}
impl<'a> Iterator for Pairs<'a> {
    type Item = (&'a str, &'a [&'a str]);
    fn next(&mut self) -> Option<Self::Item> {
        let word = *self.words.get(self.at)?;
        self.at += 1;
        Some((word, &self.words[self.at..]))
    }
}
fn rooted(words: &[&str]) -> Vec<String> {
    let root = std::cell::LazyCell::new(|| {
        let pairs = Pairs { words, at: 0 };
        pairs.filter_map(|(word, rest)| if word == "root" { rest.first().copied() } else { None }).last()
    });
    words.iter().filter_map(|word| word.strip_prefix('=')).map(|word| format!("{:?}/{word}", *root)).collect()
}
#[test]
fn a_part_of_an_iterator_made_when_asked() {
    assert_eq!(rooted(&["root", "a", "=b", "root", "c", "=d"]), ["Some(\"c\")/b", "Some(\"c\")/d"]);
    assert_eq!(rooted(&["=b"]), ["None/b"]);
}

fn lengths(words: &mut Vec<&'static str>, out: &mut Vec<usize>) {
    let mut left = words.iter().copied();
    while let Some(word) = left.next() {
        out.push(word.len() + left.next().map_or(0, str::len));
    }
    if words.len() < 3 {
        for word in ["a", "bcd"] {
            words.push(word);
            lengths(words, out);
            words.pop();
        }
    }
}
#[test]
fn an_iterator_beside_a_list_that_grows() {
    let mut out = Vec::new();
    lengths(&mut vec!["xy"], &mut out);
    assert_eq!(out, [2, 3, 3, 1, 3, 3, 5, 5, 1, 5, 3]);
}

impl<'a> Active<'a> {
    fn while_moved(&mut self) -> u32 {
        let mut found = 0;
        for x in self.left.clone() {
            self.left.next();
            self.left.next();
            found = found * 10 + x;
        }
        found
    }
}
#[test]
fn a_clone_stays() {
    let items = [1, 2, 3, 4, 5];
    let mut active = Active::new(&items);
    assert_eq!((active.while_moved(), active.left.len()), (2345, 0));
}
