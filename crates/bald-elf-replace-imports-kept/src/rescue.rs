//! Recover a section whose recorded chain broke by walking backwards
//! through local references and references from other unchanged objects.
use bald_elf_replace_drops::Facts;
use rustc_hash::FxHashMap;

pub(super) struct Inputs<'a, F> {
    pub facts: &'a mut FxHashMap<String, Option<Facts>>,
    pub load: F,
}

impl<F: Fn(&str) -> Option<Facts>> Inputs<'_, F> {
    fn get(&mut self, key: &str) -> Option<&Facts> {
        if self.facts.len() > 32 {
            return None;
        }
        self.facts.entry(key.to_owned()).or_insert_with(|| (self.load)(key)).as_ref()
    }
}

/// The cache may grow when following a definition into a different object.
/// Own the names across that lookup, but borrow each set of referring sections.
pub(super) trait References {
    fn local(&mut self, key: &str, at: usize) -> Option<(Vec<Vec<u8>>, &[usize])>;
    fn callers(&mut self, key: &str, name: &[u8]) -> Option<&[usize]>;
}

impl<F: Fn(&str) -> Option<Facts>> References for Inputs<'_, F> {
    fn local(&mut self, key: &str, at: usize) -> Option<(Vec<Vec<u8>>, &[usize])> {
        let of = self.get(key)?;
        let defined = of.defines.get(&at).cloned().unwrap_or_default();
        Some((defined, of.referred.get(&at).map(Vec::as_slice).unwrap_or_default()))
    }

    fn callers(&mut self, key: &str, name: &[u8]) -> Option<&[usize]> {
        Some(self.get(key)?.naming.get(name).map(Vec::as_slice).unwrap_or_default())
    }
}

type Section<'a> = (&'a str, u32, usize);

// Each pending caller has a path to the original section. An intact
// chain to that caller closes the path. Otherwise keep the exact caller
// for a later lookup. Charge the search only for previously unseen pairs.
struct Frontier<'a> {
    pending: Vec<Section<'a>>,
    remaining: u16,
}

/// An unavailable object or a search limit leaves liveness undecided.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Incomplete;

impl<'a> Frontier<'a> {
    fn new(start: Section<'a>) -> Self {
        Self { pending: vec![start], remaining: 256 }
    }

    fn next(&mut self, first: &mut impl FnMut(u32, usize) -> bool) -> Result<Option<Section<'a>>, Incomplete> {
        while let Some(section @ (_, owner, at)) = self.pending.pop() {
            if first(owner, at) {
                self.remaining = self.remaining.checked_sub(1).ok_or(Incomplete)?;
                return Ok(Some(section));
            }
        }
        Ok(None)
    }

    fn follow(&mut self, caller: Section<'a>, holds: &impl Fn(u32, usize) -> bool) -> bool {
        let (_, owner, from) = caller;
        if holds(owner, from) {
            return true;
        }
        self.pending.push(caller);
        false
    }
}

pub(super) fn walk<'a>(
    start: Section<'a>,
    inputs: &mut impl References,
    used: impl Fn(&[u8]) -> bool,
    naming: impl Fn(&[u8]) -> &'a [&'a str],
    recorded: impl Fn(&str) -> u32,
    holds: impl Fn(u32, usize) -> bool,
    mut first: impl FnMut(u32, usize) -> bool,
) -> Result<bool, Incomplete> {
    let mut frontier = Frontier::new(start);
    while let Some((key, owner, at)) = frontier.next(&mut first)? {
        let (defined, local) = inputs.local(key, at).ok_or(Incomplete)?;
        if defined.iter().any(|name| used(name)) {
            return Ok(true);
        }
        for &from in local {
            if frontier.follow((key, owner, from), &holds) {
                return Ok(true);
            }
        }
        // A name many objects use is asked of in a few, each user's chain first.
        for name in &defined {
            for &other in naming(name) {
                let other_owner = recorded(other);
                if other_owner == u32::MAX || other == key {
                    continue;
                }
                let users = inputs.callers(other, name).ok_or(Incomplete)?;
                for &from in users {
                    if frontier.follow((other, other_owner, from), &holds) {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
mod induction;
