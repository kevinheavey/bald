//! `aho_corasick::packed`: a search for many texts at once.
use aho_corasick::packed::Searcher;
use std::sync::Arc;

#[derive(Clone)]
pub struct Texts {
    all: Searcher,
    some: Option<Searcher>,
    first: usize,
}

impl Texts {
    fn new(texts: &[&[u8]], first: usize) -> Option<Texts> {
        let all = small(texts)?;
        let some = small(&texts[..first]);
        Some(Texts { all, some, first })
    }

    fn kind(&self, name: &[u8]) -> u32 {
        match self.all.find(name) {
            None => 0,
            Some(found) if found.pattern().as_usize() < self.first => 1,
            Some(_) => match &self.some {
                Some(some) if some.find(name).is_some() => 2,
                _ => 3,
            },
        }
    }
}

fn small(texts: &[&[u8]]) -> Option<Searcher> {
    if texts.iter().map(|t| t.len()).sum::<usize>() > 1024 {
        return None;
    }
    Searcher::new(texts).filter(|searcher| searcher.memory_usage() <= 256 << 10)
}

fn found(texts: &[&[u8]], name: &[u8]) -> Option<(usize, usize, usize)> {
    let searcher = Searcher::new(texts)?;
    let found = searcher.find(name)?;
    Some((found.pattern().as_usize(), found.start(), found.end()))
}

fn memory(count: usize, len: usize) -> Option<usize> {
    let texts: Vec<Vec<u8>> = (0..count).map(|i| vec![i as u8; len]).collect();
    let views: Vec<&[u8]> = texts.iter().map(|t| t.as_slice()).collect();
    Searcher::new(&views).map(|s| s.memory_usage())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_place_and_then_the_first_text() {
        assert_eq!(found(&[b"bcd", b"ab"], b"xabcd"), Some((1, 1, 3)));
        assert_eq!(found(&[b"ab", b"abcd"], b"xabcd"), Some((0, 1, 3)));
        assert_eq!(found(&[b"abcd", b"ab"], b"xabcd"), Some((0, 1, 5)));
        assert_eq!(found(&[b"ab", b"ab"], b"ab"), Some((0, 0, 2)));
        assert_eq!(found(&[b"abc"], b"ab"), None);
        assert_eq!(found(&[b"abc"], b""), None);
    }

    #[test]
    fn those_that_are_refused() {
        assert_eq!(memory(0, 3), None);
        assert_eq!(memory(65, 3), None);
        assert_eq!(memory(3, 0), None);
        assert_eq!(memory(17, 1), None);
        assert!(memory(16, 1).is_some() && memory(64, 2).is_some());
    }

    #[test]
    fn kinds() {
        let texts = Texts::new(&[b"alpha", b"beta", b"gamma"], 2).unwrap();
        let shared = Arc::new(texts.clone());
        let kinds = [b"none".as_slice(), b"a beta", b"gamma beta", b"gamma"].map(|name| shared.kind(name));
        assert_eq!(kinds, [0, 1, 2, 3]);
        assert_eq!(texts.kind(b"alphabet"), 1);
        assert!(Texts::new(&[b"alpha", b""], 1).is_none());
    }
}
