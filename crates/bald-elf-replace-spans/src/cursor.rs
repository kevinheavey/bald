use std::num::NonZeroU64;

/// An address and file reservation with representable ends and a used prefix.
///
/// ```compile_fail,E0616
/// use bald_elf_replace_spans::cursor::Area;
/// let mut area = Area::default();
/// area.used = 1;
/// ```
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Area {
    vaddr: u64,
    offset: u64,
    used: u64,
    capacity: u64,
}

impl Area {
    #[inline]
    pub const fn new(vaddr: u64, offset: u64, used: u64, capacity: u64) -> Option<Self> {
        if used > capacity || vaddr.checked_add(capacity).is_none() || offset.checked_add(capacity).is_none() {
            return None;
        }
        Some(Self { vaddr, offset, used, capacity })
    }
    pub const fn vaddr(self) -> u64 {
        self.vaddr
    }
    pub const fn offset(self) -> u64 {
        self.offset
    }
    pub const fn used(self) -> u64 {
        self.used
    }
    pub const fn capacity(self) -> u64 {
        self.capacity
    }
    pub const fn end(self) -> u64 {
        self.vaddr + self.capacity
    }
    #[inline]
    pub fn with_used(self, used: u64) -> Option<Self> {
        (used <= self.capacity).then_some(Self { used, ..self })
    }
    /// End an .eh_frame write with the zero length that the next append will replace.
    #[inline]
    pub fn finish_eh_frame(self, records: &mut Vec<u8>) -> Option<Self> {
        const END: [u8; 4] = 0u32.to_le_bytes();
        let used = self.used.checked_add(records.len() as u64)?;
        if used.checked_add(END.len() as u64)? > self.capacity {
            return None;
        }
        records.extend_from_slice(&END);
        Some(Self { used, ..self })
    }
    #[inline]
    pub fn cursor(self) -> Cursor {
        Cursor { next: self.vaddr + self.used, end: self.end() }
    }
}

/// The unused part of a patch segment, with a representable exclusive end.
#[derive(Clone, Copy, Debug)]
pub struct Cursor {
    next: u64,
    end: u64,
}

impl Cursor {
    /// Start after the used prefix of a segment with the given byte capacity.
    pub fn new(base: u64, used: u64, capacity: u64) -> Result<Self, &'static str> {
        let end = base.checked_add(capacity).ok_or("a patch segment extends past the address space")?;
        if used > capacity {
            return Err("a patch segment uses more than its capacity");
        }
        Ok(Self { next: base + used, end })
    }

    pub fn next(&self) -> u64 {
        self.next
    }

    pub fn end(&self) -> u64 {
        self.end
    }

    /// Reserve aligned bytes. A zero alignment means one, and a refusal preserves the cursor.
    pub fn take(&mut self, size: u64, align: u64) -> Result<u64, String> {
        let align = NonZeroU64::new(align).unwrap_or(NonZeroU64::MIN);
        let aligned = if align.is_power_of_two() {
            bald_arithmetic::checked_align_up_pow2(self.next, align.get())
        } else if self.next == 0 {
            Some(0)
        } else {
            // The first multiple at or above next starts the block after its preceding byte.
            let previous = self.next - 1;
            next_block(previous, align)
        };
        self.take_aligned(aligned, size)
    }

    /// Place .tdata in the protected segment when one exists. Keep the
    /// ordinary data or GOT prefix contiguous and the GOT whole-word sized.
    #[inline(always)]
    pub fn reserve_template(relro: &mut Self, data: &mut Self, initialized: u64, align: u64) -> Result<u64, String> {
        let area = if relro.end() != 0 { relro } else { data };
        area.take_tail(initialized.max(1), align.max(8))
    }

    /// Reserve a suffix so the growing prefix can never run into it.
    /// The caller records the returned boundary for the next patch.
    pub fn take_tail(&mut self, size: u64, align: u64) -> Result<u64, String> {
        if align.is_power_of_two()
            && let Some(at) = self.end.checked_sub(size).map(|last| last & !(align - 1))
            && at >= self.next
        {
            self.end = at;
            return Ok(at);
        }
        Err(self.full(size, self.next))
    }

    fn take_aligned(&mut self, aligned: Option<u64>, size: u64) -> Result<u64, String> {
        let at = aligned.ok_or("aligning the next patch address exceeds the address space")?;
        if let Some(next) = at.checked_add(size)
            && next <= self.end
        {
            self.next = next;
            return Ok(at);
        }
        Err(self.full(size, at))
    }

    fn full(&self, size: u64, at: u64) -> String {
        let left = self.end - self.next;
        format!("a patch segment is full: {size} bytes asked at {at:#x}, where {left} are left")
    }
}

fn next_block(previous: u64, align: NonZeroU64) -> Option<u64> {
    (previous - super::block_offset(previous, align)).checked_add(align.get())
}

#[cfg(kani)]
mod proofs;
