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
/// `K` tells the objects apart.
pub(super) trait References<K> {
    fn defined(&mut self, key: K, at: usize) -> Option<Vec<Vec<u8>>>;
    fn local(&mut self, key: K, at: usize) -> Option<&[usize]>;
    fn callers(&mut self, key: K, name: &[u8]) -> Option<&[usize]>;
}

impl<F: Fn(&str) -> Option<Facts>> References<&str> for Inputs<'_, F> {
    fn defined(&mut self, key: &str, at: usize) -> Option<Vec<Vec<u8>>> {
        Some(self.get(key)?.defines.get(&at).cloned().unwrap_or_default())
    }

    fn local(&mut self, key: &str, at: usize) -> Option<&[usize]> {
        Some(self.get(key)?.referred.get(&at).map(Vec::as_slice).unwrap_or_default())
    }

    fn callers(&mut self, key: &str, name: &[u8]) -> Option<&[usize]> {
        Some(self.get(key)?.naming.get(name).map(Vec::as_slice).unwrap_or_default())
    }
}

type Section<K> = (K, u32, usize);

/// What a search asks of the link.
pub(super) struct Questions<Used, Naming, Recorded, Holds> {
    /// Whether a live section uses a name.
    pub used: Used,
    /// The unchanged objects that name it.
    pub naming: Naming,
    /// The owner of an object in the recorded chains.
    pub recorded: Recorded,
    /// Whether the recorded chain of a section is intact.
    pub holds: Holds,
}

// Each pending caller has a path to the original section. An intact
// chain to that caller closes the path. Otherwise keep the exact caller
// for a later lookup. Charge the search only for previously unseen pairs.
struct Frontier<K> {
    pending: Vec<Section<K>>,
    remaining: u16,
}

/// An unavailable object or a search limit leaves liveness undecided.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Incomplete;

impl<K: Copy + PartialEq> Frontier<K> {
    fn new(start: Section<K>) -> Self {
        Self { pending: vec![start], remaining: 256 }
    }

    fn next(&mut self, first: &mut impl FnMut(u32, usize) -> bool) -> Result<Option<Section<K>>, Incomplete> {
        while let Some(section @ (_, owner, at)) = self.pending.pop() {
            if first(owner, at) {
                self.remaining = self.remaining.checked_sub(1).ok_or(Incomplete)?;
                return Ok(Some(section));
            }
        }
        Ok(None)
    }

    fn follow(&mut self, caller: Section<K>, holds: &impl Fn(u32, usize) -> bool) -> bool {
        let (_, owner, from) = caller;
        if holds(owner, from) {
            return true;
        }
        self.pending.push(caller);
        false
    }

    /// Follow the sections `from` of one object, up to the first that holds.
    fn follow_all(&mut self, (key, owner): (K, u32), from: &[usize], holds: &impl Fn(u32, usize) -> bool) -> bool {
        for &at in from {
            if self.follow((key, owner, at), holds) {
                return true;
            }
        }
        false
    }

    /// Follow the sections of `others`, apart from `key`, that refer to `name`.
    /// A name many objects use is asked of in a few, each user's chain first.
    fn follow_name(
        &mut self,
        (key, name): (K, &[u8]),
        others: &[K],
        inputs: &mut impl References<K>,
        recorded: &impl Fn(K) -> u32,
        holds: &impl Fn(u32, usize) -> bool,
    ) -> Result<bool, Incomplete> {
        for &other in others {
            let owner = recorded(other);
            if owner == u32::MAX || other == key {
                continue;
            }
            let users = inputs.callers(other, name).ok_or(Incomplete)?;
            if self.follow_all((other, owner), users, holds) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Follow what refers to one section, which itself did not hold.
    fn expand<'n>(
        &mut self,
        (key, owner, at): Section<K>,
        inputs: &mut impl References<K>,
        ask: &Questions<
            impl Fn(&[u8]) -> bool,
            impl Fn(&[u8]) -> &'n [K],
            impl Fn(K) -> u32,
            impl Fn(u32, usize) -> bool,
        >,
    ) -> Result<bool, Incomplete>
    where
        K: 'n,
    {
        let defined = inputs.defined(key, at).ok_or(Incomplete)?;
        if uses_any(&defined, &ask.used) {
            return Ok(true);
        }
        let local = inputs.local(key, at).ok_or(Incomplete)?;
        if self.follow_all((key, owner), local, &ask.holds) {
            return Ok(true);
        }
        for name in &defined {
            if self.follow_name((key, name), (ask.naming)(name), inputs, &ask.recorded, &ask.holds)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn uses_any(names: &[Vec<u8>], used: &impl Fn(&[u8]) -> bool) -> bool {
    for name in names {
        if used(name) {
            return true;
        }
    }
    false
}

pub(super) fn walk<'n, K: Copy + PartialEq + 'n>(
    start: Section<K>,
    inputs: &mut impl References<K>,
    ask: &Questions<impl Fn(&[u8]) -> bool, impl Fn(&[u8]) -> &'n [K], impl Fn(K) -> u32, impl Fn(u32, usize) -> bool>,
    mut first: impl FnMut(u32, usize) -> bool,
) -> Result<bool, Incomplete> {
    let mut frontier = Frontier::new(start);
    while let Some(section) = frontier.next(&mut first)? {
        if frontier.expand(section, inputs, ask)? {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(test)]
mod tests;
