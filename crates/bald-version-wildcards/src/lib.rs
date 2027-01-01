use bald_symbol_pattern::Pattern;
use bald_symbol_pattern::set::StarSet;

pub mod any;
mod index;
pub mod nodes;
pub mod rules;
use any::AnyPattern;

/// Negative filter for anchored wildcard prefixes. Hash collisions only
/// request the original matcher; they never decide whether a name matches.
#[derive(Clone, Debug, Default)]
pub struct Wildcards {
    pairs: [u64; 4],
    short: [u64; 4],
    other: bool,
    star: bool,
    can_pack: bool,
    /// The wildcards, where there are enough to share a search.
    many: Option<AnyPattern>,
    star_set: bald_par::Once<Option<StarSet>>,
}

impl Wildcards {
    /// Whether classification has needed the shared searcher yet.
    pub fn has_shared_searcher(&self) -> bool {
        self.star_set.get().is_some()
    }

    pub fn new(patterns: &[Pattern]) -> Self {
        let mut filter = Self::default();
        let mut star_globs = 0;
        for pattern in patterns {
            match pattern {
                Pattern::Raw(raw) if raw.exact => {}
                Pattern::Raw(_) => filter.other = true,
                Pattern::Exact(_) => {}
                Pattern::Any => filter.star = true,
                Pattern::Prefix(prefix) => match prefix.as_bytes() {
                    [first, second, ..] => {
                        let bit = pair(*first, *second);
                        filter.pairs[bit / 64] |= 1 << (bit % 64);
                    }
                    [first] => filter.short[*first as usize / 64] |= 1 << (*first % 64),
                    [] => filter.other = true,
                },
                Pattern::StarGlob(_) => {
                    star_globs += 1;
                    filter.other = true;
                }
                Pattern::Suffix(_) | Pattern::Glob(_) | Pattern::LlvmGlob(_) => {
                    filter.other = true;
                }
            }
        }
        filter.can_pack = star_globs >= 8;
        // Fewer are as quickly tried one by one.
        const MANY: usize = 8;
        let wildcards = || patterns.iter().filter(|pattern| pattern.is_wildcard() && !matches!(pattern, Pattern::Any));
        filter.many = (wildcards().count() >= MANY).then(|| wildcards().cloned().collect());
        filter
    }

    /// Whether the patterns had no wildcard, so that no name matches.
    pub fn is_empty(&self) -> bool {
        !self.other && !self.star && self.pairs == [0; 4] && self.short == [0; 4]
    }

    pub fn matches(&self, patterns: &[Pattern], name: &[u8], accelerate: bool) -> (bool, bool) {
        if accelerate
            && self.can_pack
            && let Some(many) = &self.many
            && many.others().len() <= SHARED
            && let Some(set) = self.star_set.get_or_init(|| StarSet::new(many.others()))
        {
            return (many.matches_affix(name) || set.matches(name), self.star);
        }
        let possible = self.other
            || name.first().is_some_and(|&first| self.short[first as usize / 64] & (1 << (first % 64)) != 0)
            || name.get(..2).is_some_and(|prefix| {
                let bit = pair(prefix[0], prefix[1]);
                self.pairs[bit / 64] & (1 << (bit % 64)) != 0
            });
        (
            possible
                && match &self.many {
                    Some(many) => many.matches(name),
                    None => patterns.iter().any(|pattern| {
                        pattern.is_wildcard() && !matches!(pattern, Pattern::Any) && pattern.matches(name)
                    }),
                },
            self.star,
        )
    }
}

fn pair(first: u8, second: u8) -> usize {
    ((first as usize).wrapping_mul(33) ^ second as usize) & 255
}

/// The most patterns that share a packed search, which tries those it does
/// not hold one by one. Longer lists have an index of all their patterns.
const SHARED: usize = 64;

#[cfg(test)]
mod tests;
