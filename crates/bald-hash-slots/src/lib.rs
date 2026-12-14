//! An open-addressing index from 64-bit hashes to records that live
//! elsewhere: each slot keeps the full hash, the record's index and its byte
//! offset, so a probe reads the slot and then, only where the hash matches,
//! the record itself.
//!
//! A deduplicating table built from a hash map of chain heads, a chain array
//! and a record-offset table reads three or four lines that depend on one
//! another for every lookup. A linker beside a busy compile waits on each in
//! turn: Bald's single-threaded link of ruff's `ty_test` slowed 17x beside
//! saturated memory bandwidth where LLD's slowed 9x, and type merging was
//! the largest part of it.

pub mod bytes;

#[derive(Clone, Copy)]
struct Slot {
    hash: u64,
    index: u32,
    offset: u32,
}

const EMPTY: Slot = Slot { hash: 0, index: u32::MAX, offset: 0 };

/// Records by hash. Slots hold at most half the table, so probes stay short.
#[derive(Clone, Default)]
pub struct Slots {
    slots: Vec<Slot>,
    used: usize,
}

impl Slots {
    /// The first slot a hash probes, by Fibonacci hashing of all 64 bits.
    fn start(&self, hash: u64) -> usize {
        let bits = self.slots.len().trailing_zeros();
        (hash.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (64 - bits)) as usize
    }

    /// The index of a record with this hash for which `equal` holds, given
    /// the record's offset.
    #[inline]
    pub fn find(&self, hash: u64, mut equal: impl FnMut(u32) -> bool) -> Option<u32> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut at = self.start(hash);
        loop {
            let slot = self.slots[at];
            if slot.index == u32::MAX {
                return None;
            }
            if slot.hash == hash && equal(slot.offset) {
                return Some(slot.index);
            }
            at = (at + 1) & mask;
        }
    }

    /// Enter a record [`Slots::find`] did not find.
    pub fn insert(&mut self, hash: u64, index: u32, offset: u32) {
        if (self.used + 1) * 2 > self.slots.len() {
            self.grow();
        }
        self.place(Slot { hash, index, offset });
        self.used += 1;
    }

    /// Enter a record, or have it replace the one for which `equal` holds:
    /// the later of two equal records is the one found. Whether it replaced.
    pub fn insert_or_replace(
        &mut self,
        hash: u64,
        index: u32,
        offset: u32,
        mut equal: impl FnMut(u32) -> bool,
    ) -> bool {
        if !self.slots.is_empty() {
            let mask = self.slots.len() - 1;
            let mut at = self.start(hash);
            while self.slots[at].index != u32::MAX {
                if self.slots[at].hash == hash && equal(self.slots[at].offset) {
                    self.slots[at] = Slot { hash, index, offset };
                    return true;
                }
                at = (at + 1) & mask;
            }
        }
        self.insert(hash, index, offset);
        false
    }

    fn place(&mut self, slot: Slot) {
        let mask = self.slots.len() - 1;
        let mut at = self.start(slot.hash);
        while self.slots[at].index != u32::MAX {
            at = (at + 1) & mask;
        }
        self.slots[at] = slot;
    }

    #[cold]
    fn grow(&mut self) {
        let size = (self.slots.len() * 2).max(64);
        let old = std::mem::replace(&mut self.slots, vec![EMPTY; size]);
        for slot in old.into_iter().filter(|slot| slot.index != u32::MAX) {
            self.place(slot);
        }
    }

    /// Records entered.
    pub fn len(&self) -> usize {
        self.used
    }

    pub fn is_empty(&self) -> bool {
        self.used == 0
    }
}

#[cfg(test)]
mod tests {
    use super::Slots;

    #[test]
    fn finds_by_hash_and_equality_and_keeps_the_later_of_equals() {
        let mut slots = Slots::default();
        // Records 0..1000 at offsets 10 * i; hashes collide in pairs.
        for i in 0..1000u32 {
            assert!(slots.find(u64::from(i / 2), |offset| offset == 10 * i).is_none());
            slots.insert(u64::from(i / 2), i, 10 * i);
        }
        assert_eq!(slots.len(), 1000);
        for i in 0..1000u32 {
            assert_eq!(slots.find(u64::from(i / 2), |offset| offset == 10 * i), Some(i));
        }
        assert_eq!(slots.find(7, |_| false), None);
        // An equal record seeded later replaces the earlier one.
        assert!(slots.insert_or_replace(3, 5000, 70, |offset| offset == 70));
        assert_eq!(slots.find(3, |offset| offset == 70), Some(5000));
        assert!(!slots.insert_or_replace(9999, 6000, 1, |_| false));
        assert_eq!(slots.len(), 1001);
    }
}
