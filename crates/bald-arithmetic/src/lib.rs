use std::ops::Range;

pub mod offsets;

/// Align `value` to a nonzero power of two.
///
/// A malformed input's addresses or alignments can push this past
/// `u64::MAX`; it wraps in every build, as release builds always did, rather
/// than panicking in debug ones. Callers that must not wrap check sizes first.
#[inline(always)]
pub const fn align_up_pow2(value: u64, alignment: u64) -> u64 {
    debug_assert!(alignment.is_power_of_two());
    value.wrapping_add(alignment - 1) & !(alignment - 1)
}

/// Align with the wrapping arithmetic required by linker-script expressions.
#[inline(always)]
pub const fn wrapping_align_up_pow2(value: u64, alignment: u64) -> u64 {
    align_up_pow2(value, alignment)
}

/// A nonzero power of two, validated once before repeated alignment operations.
#[repr(transparent)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Pow2Alignment(u64);

impl Pow2Alignment {
    /// No padding, as for ELF sections with sh_addralign zero or one.
    pub const ONE: Self = Self(1);

    #[inline(always)]
    pub const fn get(self) -> u64 {
        self.0
    }

    #[inline(always)]
    pub const fn new(alignment: u64) -> Option<Self> {
        if alignment.is_power_of_two() { Some(Self(alignment)) } else { None }
    }

    /// Round a requested alignment up to a power of two, from one for
    /// no alignment through the largest representable power, 2^63.
    #[inline]
    pub fn round_up_saturating(value: u64) -> Self {
        Self(value.checked_next_power_of_two().unwrap_or(1 << 63))
    }

    /// Bytes from the preceding aligned address, including zero.
    #[inline(always)]
    pub const fn offset(self, value: u64) -> u64 {
        value & (self.0 - 1)
    }

    #[inline(always)]
    pub const fn align_down(self, value: u64) -> u64 {
        value & !(self.0 - 1)
    }

    #[inline(always)]
    pub const fn wrapping_align_up(self, value: u64) -> u64 {
        self.align_down(value.wrapping_add(self.0 - 1))
    }

    #[inline(always)]
    pub const fn checked_align_up(self, value: u64) -> Option<u64> {
        match value.checked_add(self.0 - 1) {
            Some(aligned) => Some(self.align_down(aligned)),
            None => None,
        }
    }
}

/// Checked power-of-two alignment for values originating at input boundaries.
#[inline(always)]
pub const fn checked_align_up_pow2(value: u64, alignment: u64) -> Option<u64> {
    match Pow2Alignment::new(alignment) {
        Some(alignment) => alignment.checked_align_up(value),
        None => None,
    }
}

/// Checked alignment for formats whose alignment is not necessarily a power
/// of two (notably PE file and section layout).
#[inline(always)]
pub const fn checked_align_up(value: u64, alignment: u64) -> Option<u64> {
    if alignment == 0 {
        return None;
    }
    // Add only the missing remainder: adding `alignment - 1` first would
    // overflow for an already-aligned value near u64::MAX.
    match value % alignment {
        0 => Some(value),
        remainder => value.checked_add(alignment - remainder),
    }
}

#[inline(always)]
pub const fn checked_range(start: usize, width: usize) -> Option<Range<usize>> {
    match start.checked_add(width) {
        Some(end) => Some(start..end),
        None => None,
    }
}

/// The bits of a signed 32-bit relocation field, if the value fits.
#[inline(always)]
pub fn signed_word32(value: i64) -> Option<u32> {
    i32::try_from(value).ok().map(|word| word as u32)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn power_of_two_alignment() {
        assert_eq!(align_up_pow2(17, 16), 32);
        assert_eq!(checked_align_up_pow2(16, 16), Some(16));
        assert_eq!(checked_align_up_pow2(17, 3), None);
        assert_eq!(checked_align_up_pow2(u64::MAX, 2), None);
    }

    #[test]
    fn rounding_requested_alignment_never_wraps_to_zero() {
        let round = |n| Pow2Alignment::round_up_saturating(n).get();
        assert_eq!(round(0), 1);
        assert_eq!(round(1), 1);
        for bit in 1..=63 {
            let power = 1u64 << bit;
            assert_eq!(round(power / 2 + 1), power);
            assert_eq!(round(power), power);
        }
        assert_eq!(round((1 << 63) + 1), 1 << 63);
        assert_eq!(round(u64::MAX), 1 << 63);
    }

    #[test]
    fn validated_alignment_preserves_overflow_policy() {
        assert_eq!(size_of::<Pow2Alignment>(), size_of::<u64>());
        assert_eq!(Pow2Alignment::ONE.get(), 1);
        for bad in [0, 3, u64::MAX] {
            assert_eq!(Pow2Alignment::new(bad), None);
            assert_eq!(checked_align_up_pow2(0, bad), None);
        }
        for shift in 0..u64::BITS {
            let size = 1_u64 << shift;
            let alignment = Pow2Alignment::new(size).unwrap();
            assert_eq!(alignment.max(Pow2Alignment::ONE).get(), size);
            let last = u64::MAX - (size - 1);
            for value in [0, 1, size - 1, size, size + 1, last, last.saturating_add(1), u64::MAX] {
                assert_eq!(alignment.offset(value), value % size);
                assert_eq!(alignment.align_down(value), value / size * size);
                assert_eq!(alignment.wrapping_align_up(value), wrapping_align_up_pow2(value, size));
                assert_eq!(alignment.checked_align_up(value), checked_align_up(value, size));
            }
        }
    }

    #[test]
    fn general_alignment() {
        assert_eq!(checked_align_up(17, 10), Some(20));
        assert_eq!(checked_align_up(17, 0), None);
        assert_eq!(checked_align_up(u64::MAX, 2), None);
        // The largest multiple of a non-power-of-two alignment is in range.
        let top = u64::MAX / 10 * 10;
        assert_eq!(checked_align_up(top, 10), Some(top));
        assert_eq!(checked_align_up(top - 9, 10), Some(top));
        assert_eq!(checked_align_up(top + 1, 10), None);
        assert_eq!(checked_align_up(u64::MAX, u64::MAX), Some(u64::MAX));
        for value in 0..200 {
            for alignment in 1..40 {
                assert_eq!(checked_align_up(value, alignment), Some(value.div_ceil(alignment) * alignment));
            }
        }
    }

    #[test]
    fn range_overflow() {
        assert_eq!(checked_range(4, 3), Some(4..7));
        assert_eq!(checked_range(usize::MAX, 1), None);
    }
}
