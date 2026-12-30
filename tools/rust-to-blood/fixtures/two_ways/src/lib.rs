//! An iterator that is one of two, and lists of views that are put together.
pub enum Parts<'a, I> {
    Single(std::option::IntoIter<&'a [u8]>),
    Many(I),
}

impl<'a, I: Iterator<Item = &'a [u8]>> Iterator for Parts<'a, I> {
    type Item = &'a [u8];
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Single(one) => one.next(),
            Self::Many(many) => many.next(),
        }
    }
}

pub enum Cache<'a> {
    Empty,
    One(&'a [u8]),
    Many,
}

impl<'a> Cache<'a> {
    pub fn parts<I: Iterator<Item = &'a [u8]>>(&self, all: I) -> Parts<'a, I> {
        match self {
            Self::Empty => Parts::Single(None.into_iter()),
            Self::One(data) => Parts::Single(Some(*data).into_iter()),
            Self::Many => Parts::Many(all),
        }
    }
}

/// Counts what it is asked, so its `next` does more than ask.
pub enum Counting<'a, I> {
    Single(std::option::IntoIter<&'a [u8]>),
    Many(I, usize),
}

impl<'a, I: Iterator<Item = &'a [u8]>> Iterator for Counting<'a, I> {
    type Item = &'a [u8];
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Single(one) => one.next(),
            Self::Many(many, count) => {
                *count += 1;
                many.next()
            }
        }
    }
}

pub fn counted(data: &[u8], many: bool) -> usize {
    let pieces = data.chunks(2);
    let parts = if many { Counting::Many(pieces, 0) } else { Counting::Single(Some(data).into_iter()) };
    parts.count()
}

/// The guard would be asked for each of the two values.
pub fn asked<'a, I: Iterator<Item = &'a [u8]>>(
    data: &'a [u8],
    single: bool,
    turns: &std::cell::Cell<usize>,
    pieces: I,
) -> Parts<'a, I> {
    match single {
        true if turns.replace(5) > 1 => Parts::Single(Some(data).into_iter()),
        true => Parts::Single(None.into_iter()),
        false => Parts::Many(pieces),
    }
}

pub fn turns(data: &[u8]) -> usize {
    let turns = std::cell::Cell::new(1);
    asked(data, true, &turns, data.chunks(2)).count() + turns.get()
}

/// Only one of the two can fail.
pub fn made(data: &[u8], single: bool, from: usize) -> usize {
    let parts = match single {
        true => Parts::Single(Some(data).into_iter()),
        false => Parts::Many(data[from..].chunks(from)),
    };
    parts.count()
}

pub struct Section {
    pub start: usize,
    pub size: usize,
}

/// A part of `data`, or nothing.
pub fn bytes<'a>(data: &'a [u8], section: &Section) -> &'a [u8] {
    if section.size == 0 {
        return &[];
    }
    data.get(section.start..section.start + section.size).unwrap_or(&[])
}

pub struct Headers<'a> {
    pub name: String,
    pub data: &'a [u8],
    pub sections: Vec<Section>,
}

pub struct Object<'a> {
    pub name: String,
    pub sections: Vec<Section>,
    pub contents: Vec<&'a [u8]>,
    pub last: &'a [u8],
}

impl<'a> Headers<'a> {
    pub fn finish(self) -> Object<'a> {
        let Self { name, data, sections } = self;
        let mut contents = Vec::new();
        let mut last: &[u8] = &[];
        for section in &sections {
            last = bytes(data, section);
            contents.push(last);
        }
        Object { name, sections, contents, last }
    }
}

pub fn joined<'a>(lists: Vec<Vec<&'a [u8]>>, more: &[&'a [u8]]) -> Vec<&'a [u8]> {
    let mut all = Vec::with_capacity(lists.iter().map(Vec::len).sum::<usize>() + more.len());
    if lists.len() == 1 {
        for mut list in lists {
            all.append(&mut list);
        }
        return all;
    }
    for list in lists {
        all.extend_from_slice(&list);
        all.extend(list);
    }
    all.extend_from_slice(more);
    all
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_or_many() {
        let data = *b"abcdef";
        let show = |cache: &Cache<'_>| {
            let all: Vec<_> = cache.parts(data.chunks(4)).map(|part| part.len()).collect();
            (all, cache.parts(data.chunks(4)).next().map(|part| part[0]), cache.parts(data.chunks(4)).count())
        };
        assert_eq!(show(&Cache::Empty), (vec![], None, 0));
        assert_eq!(show(&Cache::One(b"xyz")), (vec![3], Some(b'x'), 1));
        assert_eq!(show(&Cache::Many), (vec![4, 2], Some(b'a'), 2));
        let mut texts = Vec::new();
        for part in Cache::Many.parts(data.chunks(5)) {
            texts.push(part);
        }
        assert_eq!(texts, [&b"abcde"[..], b"f"]);
    }

    #[test]
    fn counts() {
        assert_eq!(counted(b"abc", true) + counted(b"abc", false), 3);
    }

    #[test]
    fn views_of_what_was_given_away() {
        let data = b"0123456789".to_vec();
        let sections = vec![Section { start: 1, size: 3 }, Section { start: 4, size: 0 }, Section { start: 8, size: 9 }];
        let object = Headers { name: "o".into(), data: &data, sections }.finish();
        assert_eq!(object.contents, [&b"123"[..], b"", b""]);
        assert_eq!((object.name.as_str(), object.sections.len(), object.last), ("o", 3, &b""[..]));
    }

    #[test]
    fn lists_of_views() {
        let data = b"abcd".to_vec();
        let lists = |n: usize| (0..n).map(|i| vec![&data[i..], &data[..i]]).collect::<Vec<_>>();
        assert_eq!(joined(lists(1), &[&data]), [&b"abcd"[..], b""]);
        assert_eq!(joined(lists(2), &[&data[3..]]).concat(), b"abcdabcdbcdabcdad");
        assert!(joined(Vec::new(), &[]).is_empty());
    }
}
