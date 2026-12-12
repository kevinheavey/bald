//! Conditions shared by reuse of a section's own slot, a vacated slot
//! and space from a cold gap.
use bald_pe_incr_model::SectionState;

pub struct Request<'a> {
    pub rva: u64,
    /// File-backed extent of the output, in bytes.
    pub raw: u64,
    pub size: u64,
    pub align: u64,
    pub bss: bool,
    /// (symbol value within the contribution, pinned address).
    pub pins: &'a [(u64, u64)],
}

impl Request<'_> {
    /// A freed gap can extend into the zero-filled tail. Only the
    /// initialized bytes themselves have to fit in the file.
    #[inline(always)]
    pub fn in_file(&self, off: u64) -> bool {
        self.bss || off.checked_add(self.size).is_some_and(|end| end <= self.raw)
    }

    /// A pin can share the slot only if the definition stays at its old
    /// address. Otherwise the old location is reserved for a jump.
    #[inline(always)]
    pub fn clear(&self, start: u64, capacity: u64) -> bool {
        self.pins.iter().all(|&(value, rva)| rva == start + value || !(start..start + capacity).contains(&rva))
    }

    /// Test an old slot in this output. Check the suffix order last, as it
    /// may require searching the other contributions to the namespace.
    #[inline(always)]
    pub fn can_reuse(&self, previous: &SectionState, in_order: impl FnOnce(u64) -> bool) -> bool {
        self.size <= previous.capacity && {
            let start = self.rva + previous.off;
            start.is_multiple_of(self.align)
                && self.clear(start, previous.capacity.max(1))
                && self.in_file(previous.off)
                && in_order(start)
        }
    }
}
