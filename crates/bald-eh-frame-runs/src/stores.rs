//! What a record holds in the output: its input bytes, but for relocated fields.

/// What one relocation puts at an offset of its record.
#[derive(Clone, Copy)]
pub enum Store {
    Nothing,
    Byte(usize, u8),
    Half(usize, u16),
    Word(usize, u32),
    Long(usize, u64),
    /// A pointer and the byte that says how it is encoded.
    Pointer {
        encoding: (usize, u8),
        value: (usize, u64),
    },
}

/// The relocations of a table.
pub trait Relocate {
    type Error;
    /// What the relocation at `row` puts into its record, which holds `out` so far.
    fn store(&mut self, row: usize, out: &[u8]) -> Result<Store, Self::Error>;
}

/// Copy the record `input` to `out`, and store what the relocations from `first`
/// up to `last` ask for. `encoding` replaces one byte before that.
#[inline(always)]
pub fn relocate<const BE: bool, R: Relocate>(
    relocations: &mut R,
    first: usize,
    last: usize,
    input: &[u8],
    encoding: Option<(usize, u8)>,
    out: &mut [u8],
) -> Result<(), R::Error> {
    out.copy_from_slice(input);
    if let Some((at, byte)) = encoding {
        out[at] = byte;
    }
    let mut row = first;
    while row < last {
        match relocations.store(row, out) {
            Err(error) => return Err(error),
            Ok(Store::Nothing) => {}
            Ok(Store::Byte(at, value)) => out[at] = value,
            Ok(Store::Half(at, value)) => {
                out[at..at + 2].copy_from_slice(&if BE { value.to_be_bytes() } else { value.to_le_bytes() });
            }
            Ok(Store::Word(at, value)) => word::<BE>(out, at, value),
            Ok(Store::Long(at, value)) => long::<BE>(out, at, value),
            Ok(Store::Pointer { encoding: (at, byte), value: (to, value) }) => {
                out[at] = byte;
                long::<BE>(out, to, value);
            }
        }
        row += 1;
    }
    Ok(())
}

/// Store an FDE's distance to its CIE.
#[inline(always)]
pub fn link<const BE: bool>(out: &mut [u8], back: u32) {
    word::<BE>(out, 4, back);
}

#[inline(always)]
fn word<const BE: bool>(out: &mut [u8], at: usize, value: u32) {
    out[at..at + 4].copy_from_slice(&if BE { value.to_be_bytes() } else { value.to_le_bytes() });
}

#[inline(always)]
fn long<const BE: bool>(out: &mut [u8], at: usize, value: u64) {
    out[at..at + 8].copy_from_slice(&if BE { value.to_be_bytes() } else { value.to_le_bytes() });
}

#[cfg(test)]
mod tests {
    use super::*;

    impl Relocate for &[Store] {
        type Error = usize;
        fn store(&mut self, row: usize, out: &[u8]) -> Result<Store, usize> {
            if out[0] == 9 { Err(row) } else { Ok(self[row]) }
        }
    }

    #[test]
    fn stores_keep_the_other_bytes() {
        let input: [u8; 16] = std::array::from_fn(|i| i as u8);
        let mut out = [0; 16];
        let mut rows =
            &[Store::Half(0, 0x7777), Store::Word(8, 0x0102_0304), Store::Nothing, Store::Byte(15, 0xff)][..];
        assert_eq!(relocate::<false, _>(&mut rows, 1, 4, &input, Some((2, 0x1b)), &mut out), Ok(()));
        link::<false>(&mut out, 0x18);
        assert_eq!(out, [0, 1, 0x1b, 3, 0x18, 0, 0, 0, 4, 3, 2, 1, 12, 13, 14, 0xff]);
        let mut rows = &[Store::Pointer { encoding: (0, 9), value: (4, 1) }, Store::Nothing][..];
        assert_eq!(relocate::<true, _>(&mut rows, 0, 2, &input, None, &mut out), Err(1));
        assert_eq!(out, [9, 1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 1, 12, 13, 14, 15]);
    }
}
