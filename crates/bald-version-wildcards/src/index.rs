//! Which of many globs may match a name, by four bytes each needs.

use bald_symbol_pattern::Pattern;
use rustc_hash::FxHashMap;

/// Four literal bytes that every name a pattern matches holds.
type Gram = [u8; 4];

/// Fewer patterns are as quickly tried one by one.
const MANY: usize = 32;

#[derive(Clone, Debug, Default)]
pub(crate) struct GramIndex {
    /// The patterns filed under the gram that the fewest others hold.
    by_gram: FxHashMap<Gram, Vec<u32>>,
    /// Those without four literal bytes together, which any name may match.
    rest: Vec<u32>,
}

impl GramIndex {
    /// `None` for lists too short to gain from an index.
    pub(crate) fn new(patterns: &[Pattern]) -> Option<Self> {
        if patterns.len() < MANY {
            return None;
        }
        let mut holders = FxHashMap::<Gram, u32>::default();
        for pattern in patterns {
            each_gram(pattern, |gram| *holders.entry(gram).or_default() += 1);
        }
        let mut index = Self::default();
        for (at, pattern) in (0..).zip(patterns) {
            let mut rarest = None;
            each_gram(pattern, |gram| {
                let count = holders[&gram];
                if rarest.is_none_or(|(least, _)| count < least) {
                    rarest = Some((count, gram));
                }
            });
            match rarest {
                Some((_, gram)) => index.by_gram.entry(gram).or_default().push(at),
                None => index.rest.push(at),
            }
        }
        Some(index)
    }

    pub(crate) fn matches(&self, patterns: &[Pattern], name: &[u8]) -> bool {
        let any = |of: &[u32]| of.iter().any(|&at| patterns[at as usize].matches(name));
        any(&self.rest) || name.array_windows::<4>().any(|gram| self.by_gram.get(gram).is_some_and(|filed| any(filed)))
    }
}

/// Every four-byte window of the runs that a match holds as they are. A class
/// or an escape ends the search: what follows it may not be literal text.
fn each_gram(pattern: &Pattern, mut visit: impl FnMut(Gram)) {
    let (Pattern::StarGlob(_) | Pattern::Glob(_) | Pattern::LlvmGlob(_)) = pattern else {
        return;
    };
    let text = pattern.text().as_bytes();
    let literal = text.iter().position(|byte| matches!(byte, b'[' | b'\\')).unwrap_or(text.len());
    for run in text[..literal].split(|byte| matches!(byte, b'*' | b'?')) {
        run.array_windows::<4>().for_each(|&gram| visit(gram));
    }
}
