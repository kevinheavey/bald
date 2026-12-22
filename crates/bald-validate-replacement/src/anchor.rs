//! Recover a proposed section base from a local symbol reference.
//! The caller independently checks the section extent, alignment, bytes
//! and all uses after final placement. Reject wrapped symbol addresses.

pub(super) enum Field {
    Absolute([u8; 8]),
    Relative { place: u64, bytes: [u8; 4] },
}

impl Field {
    pub(super) fn base(&self, value: u64, addend: i64) -> Option<u64> {
        let target = match self {
            Self::Absolute(bytes) => i128::from(u64::from_le_bytes(*bytes)),
            Self::Relative { place, bytes } => i128::from(*place) + i128::from(i32::from_le_bytes(*bytes)),
        };
        let symbol = u64::try_from(target - i128::from(addend)).ok()?;
        symbol.checked_sub(value)
    }
}

#[test]
fn pc_bias_and_range_are_checked_before_subtracting_symbol_offset() {
    let displacement = Field::Relative { place: 0x2000, bytes: (-0x1000i32).to_le_bytes() };
    assert_eq!(displacement.base(4, -4), Some(0x1000));
    assert_eq!(displacement.base(0x1005, -4), None);
    let end = Field::Absolute(u64::MAX.to_le_bytes());
    assert_eq!(end.base(1, -1), None);
    assert_eq!(end.base(1, 0), Some(u64::MAX - 1));
}
