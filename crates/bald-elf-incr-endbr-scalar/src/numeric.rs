//! Arithmetic for an x86-64 scalar relocation at a fixed output address.
use bald_elf_types::{R_X86_64_32, R_X86_64_32S, R_X86_64_64, R_X86_64_PC32, R_X86_64_PC64, R_X86_64_PLT32};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Scalar {
    Absolute64,
    Relative64,
    Unsigned32,
    Signed32,
    Relative32,
}

impl Scalar {
    #[inline]
    pub(super) fn transition(old: u32, new: u32) -> Option<Self> {
        if old != new
            && !(matches!(old, R_X86_64_PC32 | R_X86_64_PLT32) && matches!(new, R_X86_64_PC32 | R_X86_64_PLT32))
        {
            return None;
        }
        Some(match new {
            R_X86_64_64 => Self::Absolute64,
            R_X86_64_PC64 => Self::Relative64,
            R_X86_64_32 => Self::Unsigned32,
            R_X86_64_32S => Self::Signed32,
            R_X86_64_PC32 | R_X86_64_PLT32 => Self::Relative32,
            _ => return None,
        })
    }

    #[inline]
    pub(super) fn width(self) -> usize {
        match self {
            Self::Absolute64 | Self::Relative64 => 8,
            Self::Unsigned32 | Self::Signed32 | Self::Relative32 => 4,
        }
    }

    #[inline]
    pub(super) fn encode(self, target: u64, place: u64) -> Option<u64> {
        match self {
            Self::Absolute64 => Some(target),
            Self::Relative64 => Some(target.wrapping_sub(place)),
            Self::Unsigned32 => Some(u64::from(u32::try_from(target).ok()?)),
            Self::Signed32 => Some(u64::from(i32::try_from(target as i64).ok()? as u32)),
            Self::Relative32 => Some(u64::from(i32::try_from(target.wrapping_sub(place) as i64).ok()? as u32)),
        }
    }

    #[inline(always)]
    pub(super) fn adjust(self, field: &[u8], delta: TargetDelta) -> Option<(u64, bool)> {
        let stored = if self.width() == 8 {
            u64::from_le_bytes(field.try_into().ok()?)
        } else {
            u64::from(u32::from_le_bytes(field.try_into().ok()?))
        };
        let value = match self {
            Self::Absolute64 | Self::Relative64 => stored.wrapping_add(delta.0 as u64),
            Self::Unsigned32 => u64::from(u32::try_from(stored.wrapping_add(delta.0 as u64)).ok()?),
            Self::Signed32 => {
                let adjusted = (i64::from(stored as i32) as u64).wrapping_add(delta.0 as u64) as i64;
                u64::from(i32::try_from(adjusted).ok()? as u32)
            }
            // Retain the full delta for the signed displacement range check.
            Self::Relative32 => u64::from(i32::try_from(i128::from(stored as i32) + delta.0).ok()? as u32),
        };
        Some((value, value != stored))
    }
}

/// Keep both 66-bit address-plus-addend sums wide through subtraction.
pub(super) struct TargetDelta(i128);
impl TargetDelta {
    #[inline]
    pub(super) fn between(old: super::BoundTarget, new: super::BoundTarget) -> Self {
        let target = |t: super::BoundTarget| i128::from(t.address) + i128::from(t.addend);
        Self(target(new) - target(old))
    }
}

#[cfg(kani)]
mod proofs;
#[test]
fn wide_delta_uses_both_addends_before_narrowing() {
    let old = super::BoundTarget { address: 0, addend: i64::MIN };
    let new = super::BoundTarget { address: u64::MAX, addend: i64::MAX };
    assert_eq!(TargetDelta::between(old, new).0, i128::from(u64::MAX) * 2);
    assert_eq!(TargetDelta::between(new, old).0, -i128::from(u64::MAX) * 2);
}
