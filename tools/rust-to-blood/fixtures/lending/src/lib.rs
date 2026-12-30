//! Views that Blood would tie to the wrong owner.
use std::collections::HashMap;

pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    /// The names of the pattern stay what they were when `at` changes.
    pub fn header(&mut self) -> Option<(u8, usize)> {
        if let &[id, low, high, ..] = &self.bytes[self.at..]
            && id != 0
        {
            self.at += 3;
            return Some((id, usize::from(low) | usize::from(high) << 8));
        }
        None
    }

    pub fn beside(&mut self, wanted: u8) -> Option<u8> {
        if let (1, &[first, second, ..]) = (wanted, &self.bytes[self.at..]) {
            self.at += 1;
            return Some(first * 10 + second);
        }
        None
    }
}

#[derive(Clone, Copy)]
pub struct Part<'a> {
    at: usize,
    data: &'a [u8],
}

impl<'a> Part<'a> {
    pub fn data(&self) -> &'a [u8] {
        self.data
    }
}

fn part<'a>(bytes: &'a [u8], at: usize) -> Result<Part<'a>, String> {
    if at < bytes.len() { Ok(Part { at, data: &bytes[at..] }) } else { Err("no part".into()) }
}

/// The result is from the closures, not from `seen`.
pub fn reached<'a>(from: usize, seen: &mut [bool], edges: impl Fn(usize) -> &'a [usize]) -> &'a [usize] {
    let mut at = from;
    let mut last = edges(at);
    while !seen[at] {
        seen[at] = true;
        last = edges(at);
        if let Some(&next) = last.first() {
            at = next;
        }
    }
    last
}

/// The keys are views of the rows, not of the loop's variable.
pub fn row_of(rows: &[[u8; 2]], wanted: &[u8]) -> Option<usize> {
    let mut index: HashMap<&[u8], usize> = HashMap::new();
    for (i, row) in rows.iter().enumerate() {
        index.entry(&row[..]).or_insert(i);
    }
    index.get(wanted).copied()
}

pub struct Group {
    members: Vec<Member>,
}

#[derive(Debug, PartialEq)]
pub struct Member {
    name: String,
    kind: [u8; 2],
}

pub fn sizes(groups: &[Group]) -> Vec<usize> {
    let all: Vec<&Member> = groups.iter().flat_map(|g| &g.members).collect();
    all.iter().map(|m| m.name.len()).collect()
}

pub fn one_kind(list: &[u8]) -> Option<usize> {
    let mut members = Vec::new();
    for pair in list.chunks_exact(2) {
        members.push(Member { name: "m".into(), kind: [pair[0], pair[1]] });
    }
    let kind = members.first()?.kind;
    let mut total = 0;
    for member in &members {
        if member.kind != kind {
            return None;
        }
        total += member.name.len();
    }
    Some(total)
}

pub fn after_all(text: &str) -> Option<&str> {
    let lines: Vec<&str> = text.lines().collect();
    let all = lines.iter().position(|l| l.starts_with("all:"))?;
    for line in &lines[all + 1..] {
        let line = line.trim();
        if line.ends_with(".o") {
            return Some(line);
        }
    }
    None
}

pub struct Table(Option<Vec<u32>>);

impl Table {
    /// The table is gone after the first that isn't found.
    pub fn count(&mut self, which: impl Iterator<Item = usize>) -> Option<()> {
        for i in which {
            let list = self.0.as_mut()?;
            *list.get_mut(i)? += 1;
        }
        Some(())
    }
}

pub struct Policy<'a> {
    native: &'a [u8],
    least: u8,
}

pub fn plan(policy: Policy<'_>, mut emit: impl FnMut(u8)) {
    let Policy { native, least } = policy;
    for &b in native {
        if b >= least {
            emit(b);
        }
    }
    emit(0);
}

fn ordered<'a>(equal: bool, names: impl FnOnce() -> (&'a [u8], &'a [u8])) -> std::cmp::Ordering {
    if !equal {
        return std::cmp::Ordering::Less;
    }
    let (a, b) = names();
    a.cmp(b)
}

fn word((at, len): (u8, u8)) -> &'static str {
    &"onetwosix"[usize::from(at)..usize::from(at + len)]
}

pub fn words(spans: &[(u8, u8)]) -> Vec<Vec<&'static str>> {
    spans.chunks(2).map(|pair| pair.iter().copied().map(word).collect()).collect()
}

#[derive(Clone, Copy)]
pub struct Tool {
    pub name: &'static str,
    pub flags: &'static [&'static str],
}

const TOOLS: [Tool; 2] = [Tool { name: "a", flags: &[] }, Tool { name: "bc", flags: &["-x"] }];

pub fn tool(i: usize) -> usize {
    TOOLS[i].name.len() + TOOLS[i].flags.len()
}

pub struct Named {
    name: String,
    data: Vec<u8>,
    n: u32,
    subs: Vec<Named>,
}

pub fn large_names(list: &[Named]) -> Vec<&str> {
    let mut out = Vec::new();
    for x in list {
        if x.n > 1 {
            out.push(x.name.as_str());
        }
    }
    out
}

pub fn whole_names(list: &[Named]) -> Vec<&str> {
    let mut out = Vec::new();
    for x in list {
        out.push(&x.name[..]);
    }
    out
}

pub fn all_data(list: &[Named]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    for x in list {
        out.push(x.data.as_slice());
    }
    out
}

pub fn all_names<'a>(list: &'a [Named], out: &mut Vec<&'a str>) {
    for x in list {
        out.push(&x.name);
        all_names(&x.subs, out);
    }
}

#[derive(Clone, Copy)]
pub struct Pair {
    a: u32,
    b: u32,
}

pub struct Link<'a> {
    v: u32,
    next: Option<&'a Link<'a>>,
}

/// What a pattern names stays when the place that it was found by changes.
pub struct Place<'a> {
    list: &'a [Pair],
    at: usize,
    pair: (u32, u32),
}

impl Place<'_> {
    pub fn by_index(&mut self) -> u32 {
        if let Pair { a: 1, b } = &self.list[self.at] {
            self.at += 1;
            *b
        } else {
            0
        }
    }

    pub fn whole(&mut self) -> u32 {
        if let (1, b) = self.pair {
            self.pair.1 = 9;
            b
        } else {
            0
        }
    }

    pub fn parts(&mut self) -> u32 {
        if let (1, b) = (self.pair.0, self.pair.1) {
            self.pair.1 = 9;
            b
        } else {
            0
        }
    }
}

pub fn replaced<'a>(first: &'a [Pair], second: &'a [Pair]) -> u32 {
    let mut place = Place { list: first, at: 0, pair: (0, 0) };
    if let Pair { a: 1, b } = &place.list[0] {
        place.list = second;
        return *b * 10 + place.list[0].b;
    }
    0
}

pub fn digits(link: &Link) -> u32 {
    let mut at = link;
    let mut out = 0;
    while let Link { v, next: Some(next) } = at {
        at = next;
        out = out * 10 + v;
    }
    out * 10 + at.v
}

pub fn ends(list: &[u8]) -> Vec<u8> {
    let mut list = list;
    let mut out = vec![];
    while let [first, middle @ .., end] = list {
        list = middle;
        out.push(first ^ end);
    }
    out
}

/// The first item of any list that is known.
pub fn first_known(lists: &[Vec<String>], known: &[String]) -> Result<u32, String> {
    let mut total = 0;
    for round in 0..2 {
        let known: Vec<&str> = known.iter().map(String::as_str).collect();
        let long = lists.iter().enumerate().filter(|(i, _)| *i >= round);
        if let Some(name) = long.flat_map(|(_, list)| list).find(|n| known.contains(&n.as_str())) {
            total += name.len() as u32;
            if round == 1 {
                return Err(format!("{total}{name}"));
            }
        }
    }
    Ok(total)
}

/// Keeps what its own list gave, next to that list.
pub struct Index<'a> {
    list: &'a [Named],
    least: u32,
    found: Option<Vec<&'a str>>,
}

impl<'a> Index<'a> {
    pub fn new(list: &'a [Named], least: u32) -> Self {
        let mut index = Index { list, least, found: None };
        if least > 0 {
            index.found = Some(index.names());
        }
        index
    }

    fn names(&self) -> Vec<&'a str> {
        self.list.iter().filter(|x| x.n >= self.least).map(|x| x.name.as_str()).collect()
    }
}

pub fn room(size: usize) -> bool {
    let list: Vec<u16> = Vec::with_capacity(size - 1);
    let text = String::with_capacity(size);
    list.is_empty() && text.is_empty()
}

pub fn put_back(mut list: Vec<&[u8]>) -> usize {
    let mut turns = 0;
    while let Some(x) = list.pop() {
        turns += 1;
        if x.len() > 1 {
            list.push(&x[1..]);
        }
    }
    turns
}

pub fn taken<'a>(map: &mut HashMap<&'a [u8], u32>, key: &[u8]) -> Option<u32> {
    map.remove(key)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patterns() {
        let mut reader = Reader { bytes: &[7, 1, 2, 4, 5], at: 0 };
        assert_eq!(reader.beside(1), Some(71));
        reader.at = 0;
        assert_eq!(reader.header(), Some((7, 513)));
        assert_eq!((reader.at, reader.header()), (3, None));
    }

    #[test]
    fn places() {
        let list = [Pair { a: 1, b: 2 }, Pair { a: 3, b: 4 }];
        let mut place = Place { list: &list, at: 0, pair: (1, 5) };
        assert_eq!((place.by_index(), place.at, list[1].a), (2, 1, 3));
        assert_eq!(replaced(&list, &list[1..]), 24);
        assert_eq!((place.whole(), place.pair), (5, (1, 9)));
        place.pair.1 = 7;
        assert_eq!((place.parts(), place.pair), (7, (1, 9)));
        let last = Link { v: 3, next: None };
        let middle = Link { v: 2, next: Some(&last) };
        assert_eq!(digits(&Link { v: 1, next: Some(&middle) }), 123);
        assert_eq!(ends(&[1, 2, 3, 4, 5]), [4, 6]);
    }

    #[test]
    fn names() {
        let named = |name: &str, n: u32| Named { name: name.into(), data: vec![7], n, subs: vec![] };
        let mut list = vec![named("a", 1), named("bc", 2)];
        list[0].subs.push(named("in", 3));
        assert_eq!((large_names(&list), whole_names(&list)), (vec!["bc"], vec!["a", "bc"]));
        assert_eq!(all_data(&list), [[7], [7]]);
        assert_eq!(Index::new(&list, 2).found.map(|f| f.len()), Some(1));
        assert!(Index::new(&list, 0).found.is_none());
        let lists = [vec!["ab".to_owned(), "c".into()], vec!["def".into()]];
        assert_eq!(first_known(&lists, &["c".into(), "def".into()]), Err("4def".into()));
        assert_eq!(first_known(&lists, &["ab".into()]), Ok(2));
        let mut out = vec![];
        all_names(&list, &mut out);
        assert_eq!(out, ["a", "in", "bc"]);
    }

    #[test]
    fn parts() {
        let bytes = [1, 2, 3];
        let found = part(&bytes, 1).unwrap();
        assert_eq!((found.at, found.data().len()), (1, 2));
        assert_eq!(part(&bytes, 3).err(), Some("no part".to_owned()));
    }

    #[test]
    fn closures() {
        let edges = [vec![1usize], vec![2], vec![]];
        let mut seen = [false; 3];
        assert_eq!(reached(0, &mut seen, |i| &edges[i]), &[] as &[usize]);
        assert_eq!(seen, [true; 3]);
        assert_eq!(ordered(true, || (&b"b"[..], &b"a"[..])), std::cmp::Ordering::Greater);
        let mut out = Vec::new();
        plan(Policy { native: &[3, 1, 2], least: 2 }, |b| out.push(b));
        assert_eq!(out, [3, 2, 0]);
    }

    #[test]
    fn lists() {
        assert_eq!(row_of(&[[1, 2], [3, 4], [3, 4]], &[3, 4]), Some(1));
        assert_eq!(row_of(&[[1, 2]], &[3, 4]), None);
        let member = |name: &str| Member { name: name.into(), kind: [0, 0] };
        let groups = [Group { members: vec![member("a"), member("bcd")] }, Group { members: vec![member("")] }];
        assert_eq!(sizes(&groups), [1, 3, 0]);
        assert_eq!((one_kind(&[1, 2, 1, 2]), one_kind(&[1, 2, 2, 1]), one_kind(&[])), (Some(2), None, None));
        assert_eq!(after_all("x.o\nall: y\n a.c\n b.o \nc.o"), Some("b.o"));
        assert_eq!(after_all("all: y"), None);
        assert_eq!(words(&[(0, 3), (6, 3), (3, 3)]), [vec!["one", "six"], vec!["two"]]);
    }

    #[test]
    #[should_panic(expected = "capacity overflow")]
    fn too_many() {
        room(usize::MAX);
    }

    #[test]
    fn tables() {
        assert!(room(3));
        let mut table = Table(Some(vec![0, 0]));
        assert_eq!(table.count([1, 1].into_iter()), Some(()));
        assert_eq!(table.count([0, 2, 0].into_iter()), None);
        assert_eq!(table.0, Some(vec![1, 2]));
        table.0 = None;
        assert_eq!(table.count([0].into_iter()), None);
    }
}
