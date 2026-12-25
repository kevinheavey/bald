//! Names' IDs by hash, in flat memory: a lookup reads one place, known from
//! the hash, which a batch of them can fetch ahead.
//!
//! Names with equal hashes are taken as equal, as the ELF symbol table takes
//! them: reading the bytes of a name found is a wait for memory, and an entry
//! to reach them another, for each of tens of millions of lookups. A shard
//! tells 102 of the 128 bits of XXH3 apart: of ten million different names,
//! two are taken as one with a probability of about 10^-17.

use bald_parallel_write::prefetch_read;

/// A name's hash.
pub type Key = u128;

pub fn key(name: &[u8]) -> Key {
    twox_hash::XxHash3_128::oneshot(name)
}

pub const SHARD_BITS: u32 = 6;

pub fn shard(key: Key) -> usize {
    (key >> (Key::BITS - SHARD_BITS)) as usize
}

/// The bits below the shard's, whose top ones say where a slot is.
fn tag(key: Key) -> u32 {
    (key >> (Key::BITS - SHARD_BITS - u32::BITS)) as u32
}

/// How many names ahead of its turn a name's slot is fetched.
pub const AHEAD: usize = 12;

/// What a name's shard knows of it.
#[derive(Clone, Copy)]
pub struct Slot {
    low: u64,
    tag: u32,
    pub id: u32,
}
impl Slot {
    pub fn new(key: Key, id: u32) -> Self {
        Self { low: key as u64, tag: tag(key), id }
    }
}
const FREE: u32 = u32::MAX;

/// The names of a shard. At most three quarters of the slots are taken; a
/// name's is the first free one from where its tag says on.
#[derive(Default)]
pub struct Shard {
    slots: Vec<Slot>,
    count: usize,
}

impl Shard {
    #[inline]
    fn first(&self, tag: u32) -> usize {
        ((u64::from(tag) * self.slots.len() as u64) >> u32::BITS) as usize
    }

    /// The slot that `key` has, or would take.
    #[inline]
    fn probe(&self, low: u64, tag: u32) -> usize {
        let mut at = self.first(tag);
        loop {
            let slot = &self.slots[at];
            if slot.id == FREE || slot.low == low && slot.tag == tag {
                return at;
            }
            at += 1;
            if at == self.slots.len() {
                at = 0;
            }
        }
    }

    #[inline]
    pub fn find(&self, key: Key) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        Some(self.slots[self.probe(key as u64, tag(key))].id).filter(|&id| id != FREE)
    }

    /// The ID that `new`'s name has, or else the one it gives it, and whether
    /// it did. `reserve` made room for it.
    #[inline]
    pub fn enter(&mut self, new: Slot) -> (u32, bool) {
        let at = self.probe(new.low, new.tag);
        let slot = &mut self.slots[at];
        if slot.id != FREE {
            return (slot.id, false);
        }
        *slot = new;
        self.count += 1;
        (new.id, true)
    }

    /// Give `key`, which has none, `id`.
    pub fn insert(&mut self, key: Key, id: u32) {
        if (self.count + 1) * 4 > self.slots.len() * 3 {
            self.reserve(self.count.max(12));
        }
        self.enter(Slot::new(key, id));
    }

    /// Make room for `more` names.
    pub fn reserve(&mut self, more: usize) {
        let needed = (self.count + more) * 4 / 3 + 1;
        if needed <= self.slots.len() {
            return;
        }
        let empty = vec![Slot { low: 0, tag: 0, id: FREE }; needed];
        for slot in std::mem::replace(&mut self.slots, empty) {
            if slot.id != FREE {
                let at = self.probe(slot.low, slot.tag);
                self.slots[at] = slot;
            }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = u32> {
        self.slots.iter().map(|slot| slot.id).filter(|&id| id != FREE)
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut u32> {
        self.slots.iter_mut().map(|slot| &mut slot.id).filter(|id| **id != FREE)
    }

    /// Fetch what `find` reads.
    #[inline]
    pub fn prefetch(&self, key: Key) {
        self.prefetch_slot(tag(key));
    }

    #[inline]
    fn prefetch_slot(&self, tag: u32) {
        if !self.slots.is_empty() {
            prefetch_read(&self.slots[self.first(tag)]);
        }
    }

    /// `enter` each of `names` in order, telling `entered` what it returned.
    pub fn enter_all(&mut self, names: &[Slot], mut entered: impl FnMut(&Slot, u32, bool)) {
        names.iter().take(AHEAD).for_each(|name| self.prefetch_slot(name.tag));
        for (at, name) in names.iter().enumerate() {
            if let Some(next) = names.get(at + AHEAD) {
                self.prefetch_slot(next.tag);
            }
            let (id, new) = self.enter(*name);
            entered(name, id, new);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Shard, Slot, key};

    #[test]
    fn a_shard_finds_what_it_has() {
        let mut shard = Shard::default();
        let key = |id: u32| key(&id.to_le_bytes());
        assert_eq!(shard.find(key(1)), None);
        for id in 0..20_000 {
            shard.insert(key(id), id);
        }
        shard.reserve(20_000);
        for id in 20_000..40_000 {
            assert_eq!(shard.enter(Slot::new(key(id), id)), (id, true));
        }
        for id in 0..40_000 {
            assert_eq!(shard.find(key(id)), Some(id));
            assert_eq!(shard.enter(Slot::new(key(id), 7)), (id, false));
            assert_eq!(shard.find(key(id + 40_000)), None);
        }
        shard.iter_mut().for_each(|id| *id += 1);
        let mut ids: Vec<u32> = shard.iter().collect();
        ids.sort_unstable();
        assert!(ids.into_iter().eq(1..40_001));
    }

    #[test]
    fn hashes_that_differ_in_any_bit_a_shard_tells_apart_are_two_names() {
        let mut shard = Shard::default();
        let base = key(b"name");
        shard.insert(base, 0);
        for bit in (0..64).chain(90..122) {
            assert_eq!(shard.find(base ^ (1 << bit)), None, "{bit}");
        }
        assert_eq!(shard.find(base), Some(0));
    }
}
