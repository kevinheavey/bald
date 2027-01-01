use crate::Pattern;
use rustc_hash::FxHashMap;

/// An ordered list of patterns, for finding the last that matches each of
/// many names. Exact names take one hash probe, however many there are.
pub struct LastMatch<'a> {
    patterns: Vec<&'a Pattern>,
    exact: Option<FxHashMap<&'a [u8], usize>>,
    /// The positions of the other patterns.
    globs: Vec<usize>,
}

impl<'a> LastMatch<'a> {
    /// Fewer patterns than this are quicker to try in turn.
    const MIN: usize = 16;

    pub fn new(patterns: impl IntoIterator<Item = &'a Pattern>) -> Self {
        let patterns: Vec<_> = patterns.into_iter().collect();
        let mut globs = Vec::new();
        let exact = (patterns.len() >= Self::MIN).then(|| {
            let mut exact = FxHashMap::default();
            for (at, pattern) in patterns.iter().enumerate() {
                match pattern.exact_name() {
                    Some(name) => _ = exact.insert(name, at),
                    None => globs.push(at),
                }
            }
            exact
        });
        Self { patterns, exact, globs }
    }

    /// The position of the last pattern that matches `name`.
    pub fn find(&self, name: &[u8]) -> Option<usize> {
        let Some(exact) = &self.exact else {
            return self.patterns.iter().rposition(|pattern| pattern.matches(name));
        };
        let exact = exact.get(name).copied();
        let later = self.globs.iter().rev().copied().take_while(|&at| exact.is_none_or(|exact| at > exact));
        later.into_iter().find(|&at| self.patterns[at].matches(name)).or(exact)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_list_finds_what_a_search_from_its_end_does() {
        let mut texts: Vec<String> = (0..60).map(|i| format!(".s{}", i % 40)).collect();
        for (at, glob) in [(3, ".s1*"), (20, ".t?"), (45, ".s[2-3]5"), (59, "*9")] {
            texts.insert(at, glob.to_owned());
        }
        for len in [0, 5, 15, 16, 30, texts.len()] {
            let patterns: Vec<_> = texts[..len].iter().map(|text| Pattern::parse(text)).collect();
            let rules = LastMatch::new(&patterns);
            for name in (0..50).map(|i| format!(".s{i}")).chain([".t1".into(), ".u".into(), String::new()]) {
                let plain = patterns.iter().rposition(|pattern| pattern.matches(name.as_bytes()));
                assert_eq!(rules.find(name.as_bytes()), plain, "{name} in the first {len}");
            }
        }
    }
}
