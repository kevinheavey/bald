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

#[cfg(kani)]
#[kani::proof]
fn base_is_exactly_the_nonwrapping_forward_solution() {
    // Arbitrary proposed base, symbol offset, addend and observed bits.
    // Independently encode the forward ELF expression. A field whose low
    // bits happen to agree must still fail if the result is out of range.
    let (base, offset, addend, place, bits): (u64, u64, i64, u64, u64) = kani::any();
    let relative: bool = kani::any();
    let relocation = if relative {
        Field::Relative { place, bytes: (bits as u32).to_le_bytes() }
    } else {
        Field::Absolute(bits.to_le_bytes())
    };
    let symbol = u128::from(base) + u128::from(offset);
    let absolute = symbol as i128 + i128::from(addend);
    let encoded = if relative {
        i32::try_from(absolute - i128::from(place)).is_ok_and(|v| v as u32 == bits as u32)
    } else {
        absolute == i128::from(bits)
    };
    let accepted = relocation.base(offset, addend) == Some(base);
    assert!(accepted == (symbol <= u128::from(u64::MAX) && encoded));
    kani::cover!(relative && accepted && addend == -4 && bits as u32 == 1 << 31, "furthest backward PC32");
    kani::cover!(!relative && encoded && !accepted, "wrapped symbol masked by negative addend");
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
