//! Legal byte widths of scalar relocations and unchanged instruction windows.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ScalarWidth {
    B2 = 2,
    B4 = 4,
    B8 = 8,
}

#[derive(Clone, Copy)]
#[repr(u8)]
pub enum FixedWidth {
    B1 = 1,
    B2 = 2,
    B4 = 4,
    B8 = 8,
}

impl ScalarWidth {
    /// Rebase an encoded displacement while keeping its target fixed. The
    /// returned field occupies the first `self` bytes in target byte order.
    #[inline]
    pub fn project_pc(self, bytes: &[u8], old: u32, new: u32, big: bool) -> Option<[u8; 8]> {
        let delta = i64::from(old) - i64::from(new);
        let encoded = match self {
            Self::B2 => {
                let field = bytes.first_chunk::<2>()?;
                let prior = if big { i16::from_be_bytes(*field) } else { i16::from_le_bytes(*field) };
                let value = i16::try_from(i64::from(prior) + delta).ok()?;
                u64::from(if big { value.swap_bytes() } else { value }.cast_unsigned()).to_le_bytes()
            }
            Self::B4 => {
                let field = bytes.first_chunk::<4>()?;
                let prior = if big { i32::from_be_bytes(*field) } else { i32::from_le_bytes(*field) };
                let value = i32::try_from(i64::from(prior) + delta).ok()?;
                u64::from(if big { value.swap_bytes() } else { value }.cast_unsigned()).to_le_bytes()
            }
            Self::B8 => {
                let field = *bytes.first_chunk::<8>()?;
                let prior = if big { i64::from_be_bytes(field) } else { i64::from_le_bytes(field) };
                let value = prior.wrapping_add(delta);
                if big { value.to_be_bytes() } else { value.to_le_bytes() }
            }
        };
        Some(encoded)
    }
}

#[cfg(kani)]
mod proofs {
    use super::ScalarWidth;
    macro_rules! check_pc {
        ($name:ident, $width:ident, $int:ty, $expected:expr) => {
            #[kani::proof]
            fn $name() {
                let old: u32 = kani::any();
                let new: u32 = kani::any();
                let before: $int = kani::any();
                let big: bool = kani::any();
                let n = size_of::<$int>();
                let bytes = if big { before.to_be_bytes() } else { before.to_le_bytes() };
                let actual = ScalarWidth::$width.project_pc(&bytes, old, new, big).map(|out| {
                    let field = out[..n].try_into().unwrap();
                    if big { <$int>::from_be_bytes(field) } else { <$int>::from_le_bytes(field) }
                });
                let exact = i128::from(before) + i128::from(old) - i128::from(new);
                assert_eq!(actual, ($expected)(exact));
            }
        };
    }
    check_pc!(pc16, B2, i16, |v| i16::try_from(v).ok());
    check_pc!(pc32, B4, i32, |v| i32::try_from(v).ok());
    check_pc!(pc64, B8, i64, |v| Some(v as i64));
}
