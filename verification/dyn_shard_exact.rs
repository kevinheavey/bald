//! Verification-only byte-exact substitute for the direct table.
use std::marker::PhantomData;

/// Owns its bytes, since the callers lend a fragment for one lookup only.
#[derive(Clone, Default)]
struct Slot {
    hash: u64,
    bytes: Box<[u8]>,
    out: u32,
}

pub struct Table<'link> {
    slots: Vec<Slot>,
    occupied: Vec<u64>,
    used: usize,
    lifetime: PhantomData<&'link [u8]>,
}

impl Table<'_> {
    pub fn with_capacity(entries: usize) -> Self {
        let buckets = entries.saturating_mul(2).max(16).next_power_of_two();
        Self {
            slots: vec![Slot::default(); buckets],
            occupied: vec![0; buckets.div_ceil(64)],
            used: 0,
            lifetime: PhantomData,
        }
    }

    #[inline]
    pub fn prefetch(&self, hash: u64) {
        #[cfg(target_arch = "x86_64")]
        // SAFETY: the masked index is inside this live allocation. The hint
        // does not dereference a fragment or mutate the table.
        unsafe {
            core::arch::x86_64::_mm_prefetch(
                self.slots.as_ptr().add(hash as usize & (self.slots.len() - 1)).cast(),
                core::arch::x86_64::_MM_HINT_T0,
            );
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = hash;
    }

    /// The output offset of `fragment`, whose scan hashes are `(hash, hash2)`,
    /// and whether this call placed it.
    #[inline]
    pub fn get_or_insert<const CHECK_ALIGN: bool>(
        &mut self,
        (hash, _second): (u64, u64),
        fragment: &[u8],
        align: u64,
        local: &mut u64,
    ) -> (u64, bool) {
        let mut index = hash as usize & (self.slots.len() - 1);
        loop {
            if self.occupied[index / 64] & (1 << (index % 64)) == 0 {
                if self.used >= self.slots.len() * 2 / 3 {
                    self.grow();
                    index = hash as usize & (self.slots.len() - 1);
                    continue;
                }
                let out = bald_arithmetic::align_up_pow2(*local, align);
                *local = out + fragment.len() as u64;
                self.slots[index] = Slot { hash, bytes: fragment.into(), out: out as u32 };
                self.occupied[index / 64] |= 1 << (index % 64);
                self.used += 1;
                return (out, true);
            }
            let slot = &self.slots[index];
            if slot.hash == hash && (!CHECK_ALIGN || (slot.out as u64) & (align - 1) == 0) && *slot.bytes == *fragment {
                return (slot.out as u64, false);
            }
            index = (index + 1) & (self.slots.len() - 1);
        }
    }

    #[cold]
    fn grow(&mut self) {
        let mut slots = vec![Slot::default(); self.slots.len().checked_mul(2).expect("merge table too large")];
        let mut occupied = vec![0u64; slots.len().div_ceil(64)];
        // Start at a gap to visit each probe cluster in insertion order
        // for a given hash, even when it wraps past the last bucket. Two
        // copies at different alignments must retain their lookup priority.
        let start =
            (0..self.slots.len()).find(|&i| self.occupied[i / 64] & (1 << (i % 64)) == 0).expect("bounded occupancy");
        for delta in 0..self.slots.len() {
            let old = (start + delta) & (self.slots.len() - 1);
            if self.occupied[old / 64] & (1 << (old % 64)) == 0 {
                continue;
            }
            let slot = std::mem::take(&mut self.slots[old]);
            let mut index = slot.hash as usize & (slots.len() - 1);
            while occupied[index / 64] & (1 << (index % 64)) != 0 {
                index = (index + 1) & (slots.len() - 1);
            }
            slots[index] = slot;
            occupied[index / 64] |= 1 << (index % 64);
        }
        self.slots = slots;
        self.occupied = occupied;
    }
}
