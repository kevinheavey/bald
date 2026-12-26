//! Share SIMD substring searches for large lists of `*literal*` patterns.

use aho_corasick::packed::Searcher;

use crate::Pattern;

#[derive(Clone, Debug)]
pub struct StarSet {
    /// The literals of the `*literal*` patterns.
    literals: Searcher,
    /// Patterns of several literals between stars.
    parts: Option<Parts>,
    fallback: Vec<Pattern>,
}

/// `*first*second*` matches no name without `first`. Most names hold none of
/// these and no lone literal, which one search tells.
#[derive(Clone, Debug)]
struct Parts {
    /// The lone literals, and after them the first literal of each pattern.
    any: Searcher,
    literals: usize,
    patterns: Vec<Pattern>,
}

impl StarSet {
    /// Exact names and `*` retain their caller's separate priority rules.
    /// Only unanchored globs share the packed search. Anchored globs retain
    /// their original complete matcher.
    pub fn new(patterns: &[Pattern]) -> Option<Self> {
        let mut needles = Vec::new();
        let mut firsts = Vec::new();
        let mut parts = Vec::new();
        let mut fallback = Vec::new();
        for pattern in patterns {
            if let Pattern::StarGlob(glob) = pattern
                && glob.prefix == 0
                && glob.suffix == 0
                && let Some(first) = glob.pieces.first().map(|piece| piece.needle()).filter(|first| first.len() >= 3)
            {
                if glob.pieces.len() == 1 {
                    needles.push(first);
                } else {
                    firsts.push(first);
                    parts.push(pattern.clone());
                }
            } else if pattern.is_wildcard() && !matches!(pattern, Pattern::Any) {
                fallback.push(pattern.clone());
            }
        }
        let literals = searcher(&needles)?;
        let parts = if parts.is_empty() {
            None
        } else {
            let literals = needles.len();
            firsts.sort_unstable();
            firsts.dedup();
            needles.extend(firsts);
            match searcher(&needles) {
                Some(any) => Some(Parts { any, literals, patterns: parts }),
                None => {
                    fallback.append(&mut parts);
                    None
                }
            }
        };
        Some(Self { literals, parts, fallback })
    }

    pub fn matches(&self, name: &[u8]) -> bool {
        let shared = match &self.parts {
            None => self.literals.find(name).is_some(),
            Some(parts) => match parts.any.find(name) {
                None => false,
                Some(found) if found.pattern().as_usize() < parts.literals => true,
                Some(_) => {
                    self.literals.find(name).is_some() || parts.patterns.iter().any(|pattern| pattern.matches(name))
                }
            },
        };
        shared || self.fallback.iter().any(|pattern| pattern.matches(name))
    }
}

/// Keep construction and storage bounded. Unsupported CPUs or pattern shapes
/// retain the ordinary matcher when packed construction fails.
fn searcher(needles: &[&[u8]]) -> Option<Searcher> {
    if !(8..=64).contains(&needles.len()) || needles.iter().map(|p| p.len()).sum::<usize>() > 1024 {
        return None;
    }
    Searcher::new(needles).filter(|searcher| searcher.memory_usage() <= 256 << 10)
}
