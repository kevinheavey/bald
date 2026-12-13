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
        let align = align.max(1);
        let aligned = if align.is_power_of_two() {
            bald_arithmetic::checked_align_up_pow2(self.next, align)
        } else if self.next == 0 {
            Some(0)
        } else {
            // The first multiple at or above next starts the block after its preceding byte.
            let previous = self.next - 1;
            next_block(previous, align, previous % align)
        };
        self.take_aligned(aligned, size)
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

fn next_block(previous: u64, align: u64, remainder: u64) -> Option<u64> {
    (previous - remainder).checked_add(align)
}

#[cfg(kani)]
mod proofs;
