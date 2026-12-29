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
