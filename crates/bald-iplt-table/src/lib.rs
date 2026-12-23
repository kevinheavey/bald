//! The IFUNC canonical-address table (`.iplt`/`.igot`): one slot per
//! IFUNC target that needs a canonical address.

use bald_got_key::GotTarget;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::hash_map::Entry;

bald_id::define_u32_id! {
    /// Slot in the IFUNC canonical-address table (`.iplt`/`.igot`).
    pub struct IpltSlotId;
}

impl IpltSlotId {
    #[inline]
    pub const fn byte_offset(self, entry_size: u64) -> u64 {
        self.get() as u64 * entry_size
    }
}

#[derive(Clone, Default)]
pub struct IpltTable {
    pub slots: FxHashMap<GotTarget, IpltSlotId>,
    pub keys: Vec<GotTarget>,
    pub canonical: FxHashSet<GotTarget>,
    /// Exported local IFUNCs whose data words receive the resolver result.
    pub resolver_words: FxHashSet<GotTarget>,
}

impl IpltTable {
    pub fn try_add(&mut self, key: GotTarget) -> bool {
        if let Entry::Vacant(e) = self.slots.entry(key) {
            let Some(index) = IpltSlotId::try_from_usize(self.keys.len()) else {
                return false;
            };
            e.insert(index);
            self.keys.push(key);
        }
        true
    }
    /// Whether each slot's stub is an address of its IFUNC, not only called.
    pub fn address_taken(&self) -> Vec<bool> {
        let mut taken = vec![false; self.keys.len()];
        for slot in self.canonical.iter().filter_map(|target| self.slots.get(target)) {
            taken[slot.index()] = true;
        }
        taken
    }
}
