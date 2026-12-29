//! Whether any of many wildcards matches a name.

use crate::index::GramIndex;
use bald_symbol_pattern::Pattern;
use std::collections::BTreeSet;
use std::ops::Bound;

/// Wildcards tested together. `prefix*` and `*suffix`, nearly all that long
/// lists hold, take one ordered search each however many there are.
#[derive(Clone, Debug, Default)]
pub struct AnyPattern {
    prefixes: Affixes,
    /// Each with its bytes reversed.
    suffixes: Affixes,
    longest_suffix: usize,
    others: Vec<Pattern>,
    /// Finds candidates among `others`, once a name needs them.
    index: bald_par::Once<Option<GramIndex>>,
}

/// Prefixes of which none starts with another: the longer one adds no match.
#[derive(Clone, Debug, Default)]
struct Affixes(BTreeSet<Vec<u8>>);

impl Affixes {
    /// Every string between a prefix of `name` and `name` starts with that
    /// prefix, so if a prefix of `name` is here it is the last entry not
    /// after `name`.
    fn matches(&self, name: &[u8]) -> bool {
        let last = self.0.range::<[u8], _>((Bound::Unbounded, Bound::Included(name))).next_back();
        last.is_some_and(|prefix| name.starts_with(prefix))
    }

    fn insert(&mut self, prefix: Vec<u8>) {
        if self.matches(&prefix) {
            return;
        }
        while let Some(longer) = self.0.range::<[u8], _>((Bound::Included(&prefix[..]), Bound::Unbounded)).next()
            && longer.starts_with(&prefix)
        {
            let longer = longer.clone();
            self.0.remove(&longer);
        }
        self.0.insert(prefix);
    }
}

impl AnyPattern {
    pub fn push(&mut self, pattern: Pattern) {
        match pattern {
            Pattern::Prefix(prefix) => self.prefixes.insert(prefix.into_bytes()),
            Pattern::Suffix(suffix) => {
                self.longest_suffix = self.longest_suffix.max(suffix.len());
                self.suffixes.insert(suffix.bytes().rev().collect());
            }
            Pattern::Raw(_)
            | Pattern::Exact(_)
            | Pattern::Any
            | Pattern::StarGlob(_)
            | Pattern::Glob(_)
            | Pattern::LlvmGlob(_) => {
                self.others.push(pattern);
                self.index = Default::default();
            }
        }
    }

    pub fn matches(&self, name: &[u8]) -> bool {
        self.matches_affix(name)
            || (!self.others.is_empty()
                && match self.index.get_or_init(|| GramIndex::new(&self.others)) {
                    Some(index) => index.matches(&self.others, name),
                    None => self.others.iter().any(|other| other.matches(name)),
                })
    }

    /// Whether a `prefix*` or `*suffix` matches.
    pub(crate) fn matches_affix(&self, name: &[u8]) -> bool {
        (!self.prefixes.0.is_empty() && self.prefixes.matches(name)) || self.matches_suffix(name)
    }

    /// The patterns of other shapes.
    pub(crate) fn others(&self) -> &[Pattern] {
        &self.others
    }

    fn matches_suffix(&self, name: &[u8]) -> bool {
        if self.suffixes.0.is_empty() {
            return false;
        }
        let end = name.iter().rev().take(self.longest_suffix);
        let mut buffer = [0; 128];
        if self.longest_suffix > buffer.len() {
            return self.suffixes.matches(&end.copied().collect::<Vec<u8>>());
        }
        let mut len = 0;
        for (slot, &byte) in buffer.iter_mut().zip(end) {
            *slot = byte;
            len += 1;
        }
        self.suffixes.matches(&buffer[..len])
    }
}

impl Extend<Pattern> for AnyPattern {
    fn extend<T: IntoIterator<Item = Pattern>>(&mut self, patterns: T) {
        patterns.into_iter().for_each(|pattern| self.push(pattern));
    }
}

impl FromIterator<Pattern> for AnyPattern {
    fn from_iter<T: IntoIterator<Item = Pattern>>(patterns: T) -> Self {
        let mut any = Self::default();
        any.extend(patterns);
        any
    }
}
