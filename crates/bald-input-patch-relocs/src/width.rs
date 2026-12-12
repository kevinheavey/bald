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

impl crate::RelocTransplant {
    /// Rebase an encoded displacement while keeping its target fixed. The
    /// returned field occupies the first `reloc.width()` bytes in target byte order.
    #[inline]
    pub fn project_pc(self, bytes: &[u8], big: bool) -> Option<[u8; 8]> {
        let crate::PatchReloc::Pc(width) = self.reloc else { return None };
        let delta = i64::from(self.old_offset) - i64::from(self.new_offset);
        let encoded = match width {
            ScalarWidth::B2 => {
                let field = bytes.first_chunk::<2>()?;
                let prior = if big { i16::from_be_bytes(*field) } else { i16::from_le_bytes(*field) };
                let value = i16::try_from(i64::from(prior) + delta).ok()?;
                u64::from(if big { value.swap_bytes() } else { value }.cast_unsigned()).to_le_bytes()
            }
            ScalarWidth::B4 => {
                let field = bytes.first_chunk::<4>()?;
                let prior = if big { i32::from_be_bytes(*field) } else { i32::from_le_bytes(*field) };
                let value = bald_arithmetic::signed_word32(i64::from(prior) + delta)?;
                u64::from(if big { value.swap_bytes() } else { value }).to_le_bytes()
            }
            ScalarWidth::B8 => {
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
                let transplant = crate::RelocTransplant {
                    old_offset: old,
                    new_offset: new,
                    reloc: crate::PatchReloc::Pc(ScalarWidth::$width),
                };
                let actual = transplant.project_pc(&bytes, big).map(|out| {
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

#[cfg(test)]
mod tests {
    use super::ScalarWidth;
    use crate::{PatchReloc, RelocTransplant};

    #[test]
    fn pc_adjustment_follows_the_transplant() {
        for width in [ScalarWidth::B2, ScalarWidth::B4, ScalarWidth::B8] {
            for big in [false, true] {
                let n = width as usize;
                for (old_offset, new_offset, expected) in [(7, 3, 4i64), (3, 7, -4)] {
                    let t = RelocTransplant { old_offset, new_offset, reloc: PatchReloc::Pc(width) };
                    let got = t.project_pc(&[0; 8], big).unwrap();
                    if big {
                        assert_eq!(got[..n], expected.to_be_bytes()[8 - n..]);
                    } else {
                        assert_eq!(got[..n], expected.to_le_bytes()[..n]);
                    }
                    assert!(t.project_pc(&[0; 8][..n - 1], big).is_none());
                    let absolute = RelocTransplant { reloc: PatchReloc::Abs(width), ..t };
                    assert!(absolute.project_pc(&[0; 8], big).is_none());
                }
                let t = RelocTransplant { old_offset: 1, new_offset: 0, reloc: PatchReloc::Pc(width) };
                let mut max = [255; 8];
                max[if big { 0 } else { n - 1 }] = 127;
                assert_eq!(t.project_pc(&max, big).is_some(), width == ScalarWidth::B8);
            }
        }
    }
}
