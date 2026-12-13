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

pub(super) fn walk<'a>(
    start: (&'a str, u32, usize),
    inputs: &mut impl References,
    used: impl Fn(&[u8]) -> bool,
    naming: impl Fn(&[u8]) -> &'a [&'a str],
    recorded: impl Fn(&str) -> u32,
    holds: impl Fn(u32, usize) -> bool,
    mut first: impl FnMut(u32, usize) -> bool,
) -> bool {
    let mut queue = vec![start];
    let mut visited = 0;
    while let Some((key, owner, at)) = queue.pop() {
        if !first(owner, at) {
            continue;
        }
        visited += 1;
        if visited > 256 {
            return false;
        }
        let Some((defined, local)) = inputs.local(key, at) else { return false };
        if defined.iter().any(|name| used(name)) {
            return true;
        }
        for &from in local {
            if holds(owner, from) {
                return true;
            }
            queue.push((key, owner, from));
        }
        // A name many objects use is asked of in a few, each user's chain first.
        for name in &defined {
            for &other in naming(name) {
                let other_owner = recorded(other);
                if other_owner == u32::MAX || other == key {
                    continue;
                }
                let Some(users) = inputs.callers(other, name) else { return false };
                for &from in users {
                    if holds(other_owner, from) {
                        return true;
                    }
                    queue.push((other, other_owner, from));
                }
            }
        }
    }
    false
}

#[cfg(test)]
mod tests;
