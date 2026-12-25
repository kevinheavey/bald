//! The IFUNC canonical-address table (`.iplt`/`.igot`): one slot per
//! IFUNC target that needs a canonical address.

use bald_elf_abi::Rela;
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

/// `.igot`: one word for each stub, which jumps through it.
#[derive(Clone, Copy)]
pub struct Igot {
    pub address: u64,
    /// The size of a word, or of an ELFv1 descriptor, into which the loader copies the resolver's choice.
    pub word: u64,
}

impl Igot {
    #[inline]
    pub fn slot(self, index: usize) -> u64 {
        self.address + index as u64 * self.word
    }

    /// The relocation of type `kind` with which the loader fills a word with the resolver's choice.
    #[inline]
    pub fn record(self, index: usize, kind: u32, resolver: u64) -> Rela {
        Rela { r_offset: self.slot(index), r_info: u64::from(kind), r_addend: resolver as i64 }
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
