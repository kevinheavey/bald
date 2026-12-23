//! An `.eh_frame_hdr` whose addresses are 32-bit offsets: where `.eh_frame`
//! starts, and a search table with the code and record address of each FDE.
use bald_par::Par;
use rayon::prelude::*;

/// What an offset cannot reach.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Far {
    /// The start of `.eh_frame`.
    Frames,
    /// The code at this address.
    Code(u64),
    /// An FDE.
    Record,
}

/// Rows that one thread writes at a time.
const RUN: usize = 4096;

/// The bytes before the first row.
pub const LEAD: usize = 12;

/// `offset` as a signed word, or modulo 2^32 on a target whose addresses wrap there.
#[inline]
fn word<const WRAPS: bool>(offset: u64) -> Option<u32> {
    if WRAPS { Some(offset as u32) } else { bald_binary_write::signed32(offset as i64) }
}

#[inline]
fn put<const BIG: bool>(out: &mut [u8], at: usize, value: u32) {
    let bytes = if BIG { value.to_be_bytes() } else { value.to_le_bytes() };
    out[at..at + 4].copy_from_slice(&bytes);
}

/// Write the header at `address` into `out`, which has room for exactly its
/// rows. `frames` is the address of `.eh_frame`. `table` has the code and
/// record address of each FDE, in the order of the code, and `count` rows.
pub fn write<const WRAPS: bool, const BIG: bool>(
    par: &Par,
    out: &mut [u8],
    address: u64,
    frames: u64,
    table: &[(u64, u64)],
    count: u32,
) -> Result<(), Far> {
    let Some(start) = word::<WRAPS>(frames.wrapping_sub(address.wrapping_add(4))) else {
        return Err(Far::Frames);
    };
    out[0] = 1; // Version.
    out[1] = 0x1b; // DW_EH_PE_pcrel | sdata4
    out[2] = 0x03; // DW_EH_PE_udata4
    out[3] = 0x3b; // DW_EH_PE_datarel | sdata4
    put::<BIG>(out, 4, start);
    put::<BIG>(out, 8, count);
    par.chunks_mut(&mut out[LEAD..], 8 * RUN)
        .zip(par.chunks(table, RUN))
        .try_for_each(|(out, table)| rows::<WRAPS, BIG>(out, table, address))
}

/// Write one run of rows. Selecting the target once per table keeps its
/// tests out of this loop.
fn rows<const WRAPS: bool, const BIG: bool>(out: &mut [u8], table: &[(u64, u64)], address: u64) -> Result<(), Far> {
    let mut row = 0;
    while row < table.len() {
        let (code, record) = table[row];
        let Some(near) = word::<WRAPS>(code.wrapping_sub(address)) else {
            return Err(Far::Code(code));
        };
        let Some(fde) = word::<WRAPS>(record.wrapping_sub(address)) else {
            return Err(Far::Record);
        };
        put::<BIG>(out, row * 8, near);
        put::<BIG>(out, row * 8 + 4, fde);
        row += 1;
    }
    Ok(())
}

#[cfg(test)]
#[expect(clippy::disallowed_methods, reason = "a test starts its own root Par")]
mod tests {
    use super::*;

    #[test]
    fn gnu_elf32_header_offsets_wrap_at_the_target_address_width() {
        let offset = 0xfff0_0000u64.wrapping_sub(0x0804_9000);
        assert_eq!(word::<true>(offset), Some(0xf7eb_7000));
        assert_eq!(word::<false>(offset), None);
        let reverse = 0x10000u64.wrapping_sub(0xfff0_0000);
        assert_eq!(word::<true>(reverse), Some(0x0011_0000));
        assert_eq!(word::<false>(reverse), None);
        assert_eq!(word::<false>((-16i64) as u64), Some(0xffff_fff0));
    }

    #[test]
    fn a_header_holds_offsets_in_the_order_of_its_table() {
        let table = [(0x1000, 0x3010), (0x1040, 0x3000)];
        let mut little = [0xff; 28];
        Par::enter(|par| write::<false, false>(par, &mut little, 0x2000, 0x3000, &table, 2)).unwrap();
        let words: Vec<_> = little.as_chunks::<4>().0.iter().map(|word| i32::from_le_bytes(*word)).collect();
        assert_eq!(words, [0x3b03_1b01, 0xffc, 2, -0x1000, 0x1010, -0xfc0, 0x1000]);
        let mut big = [0xff; 28];
        Par::enter(|par| write::<false, true>(par, &mut big, 0x2000, 0x3000, &table, 2)).unwrap();
        assert_eq!(big[..4], little[..4]);
        for (big, little) in big[4..].as_chunks::<4>().0.iter().zip(little[4..].as_chunks::<4>().0) {
            assert_eq!(u32::from_be_bytes(*big), u32::from_le_bytes(*little));
        }
    }

    #[test]
    fn an_offset_past_a_signed_word_names_what_is_far() {
        let far = |frames, table: &[(u64, u64)]| {
            let mut out = vec![0; LEAD + 8 * table.len()];
            Par::enter(|par| write::<false, false>(par, &mut out, 0, frames, table, table.len() as u32))
        };
        assert_eq!(far(0x8000_0003, &[(0x7fff_ffff, 0x7fff_ffff)]), Ok(()));
        assert_eq!(far(0x8000_0004, &[]), Err(Far::Frames));
        assert_eq!(far(0, &[(0x8000_0000, 0)]), Err(Far::Code(0x8000_0000)));
        assert_eq!(far(0, &[(0, 0x8000_0000)]), Err(Far::Record));
    }
}
