use crate::index::GramIndex;
use bald_symbol_pattern::Pattern;
use rustc_hash::FxHashMap;

/// An ordered list of patterns, for finding the first or the last that
/// matches each of many names, without trying each.
#[derive(Clone, Debug)]
pub struct Rules {
    /// Every place is counted from the end if the first match is wanted.
    from_end: Option<usize>,
    exact: FxHashMap<Box<[u8]>, usize>,
    /// Those that are a `prefix*`, without the star.
    prefixes: FxHashMap<Box<[u8]>, usize>,
    /// How long those are, each length once.
    lengths: Vec<usize>,
    /// The other patterns, and their places, which ascend.
    wildcards: Vec<Pattern>,
    places: Vec<usize>,
    index: Option<GramIndex>,
}

impl Rules {
    /// To find the last match.
    pub fn last<'a>(patterns: impl IntoIterator<Item = &'a Pattern>) -> Self {
        let (mut exact, mut prefixes) = (FxHashMap::default(), FxHashMap::<Box<[u8]>, usize>::default());
        let (mut wildcards, mut places) = (Vec::new(), Vec::new());
        for (place, pattern) in patterns.into_iter().enumerate() {
            if let Some(name) = pattern.exact_name() {
                exact.insert(name.into(), place);
            } else if let Pattern::Prefix(prefix) = pattern {
                prefixes.insert(prefix.as_bytes().into(), place);
            } else {
                wildcards.push(pattern.clone());
                places.push(place);
            }
        }
        let index = GramIndex::new(&wildcards);
        let mut lengths: Vec<usize> = prefixes.keys().map(|prefix| prefix.len()).collect();
        lengths.sort_unstable();
        lengths.dedup();
        Self { from_end: None, exact, prefixes, lengths, wildcards, places, index }
    }

    /// To find the first match.
    pub fn first<'a>(
        patterns: impl IntoIterator<Item = &'a Pattern, IntoIter: ExactSizeIterator + DoubleEndedIterator>,
    ) -> Self {
        let patterns = patterns.into_iter();
        let from_end = Some(patterns.len());
        Self { from_end, ..Self::last(patterns.rev()) }
    }

    /// The position in the list of the pattern that decides on `name`.
    pub fn find(&self, name: &[u8]) -> Option<usize> {
        let mut best = self.exact.get(name).copied();
        for prefix in self.lengths.iter().map_while(|&length| name.get(..length)) {
            best = best.max(self.prefixes.get(prefix).copied());
        }
        let mut improve = |wildcards: &mut dyn Iterator<Item = usize>| {
            for at in wildcards {
                if best.is_some_and(|best| best > self.places[at]) {
                    break;
                }
                if self.wildcards[at].matches(name) {
                    best = Some(self.places[at]);
                    break;
                }
            }
        };
        match &self.index {
            None => improve(&mut (0..self.wildcards.len()).rev()),
            Some(index) => {
                index.any(name, |list| {
                    improve(&mut list.iter().rev().map(|&at| at as usize));
                    false
                });
            }
        }
        best.map(|place| self.from_end.map_or(place, |patterns| patterns - 1 - place))
    }

    pub fn matches(&self, name: &[u8]) -> bool {
        self.find(name).is_some()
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
        texts.extend(
            (0..50).map(|i| ["abc", ".s", "x"][i % 3].to_owned() + ["*", "", "?*"][i % 7 % 3] + &format!("{i}*")),
        );
        texts.extend((0..50).map(|i| format!("*.s{}", i % 30)));
        for (len, lld) in [0, 5, 15, 16, 30, 64, texts.len()].into_iter().flat_map(|len| [(len, false), (len, true)]) {
            let parse = |text: &String| if lld { Pattern::parse_lld(text).unwrap() } else { Pattern::parse(text) };
            let patterns: Vec<_> = texts[..len].iter().map(parse).collect();
            let (last, first) = (Rules::last(&patterns), Rules::first(&patterns));
            for name in (0..50)
                .map(|i| format!(".s{i}"))
                .chain([".t1", ".u", "", "abc.s7", "abc16", "xabc.s16", "x.s29", ".sq10"].map(String::from))
            {
                let plain = patterns.iter().rposition(|pattern| pattern.matches(name.as_bytes()));
                assert_eq!(last.find(name.as_bytes()), plain, "{name} in the first {len}");
                let plain = patterns.iter().position(|pattern| pattern.matches(name.as_bytes()));
                assert_eq!(first.find(name.as_bytes()), plain, "{name} in {len}");
            }
        }
    }
}
