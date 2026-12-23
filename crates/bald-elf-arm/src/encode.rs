//! A 32-bit Thumb-2 instruction is two little-endian halfwords, the first in
//! the low half of the word these functions take. Every writer keeps the
//! bits outside its field, so opcode, condition and registers survive.

use crate::Field;

#[inline]
fn bit<const N: u32>(v: u32) -> u32 {
    (v >> N) & 1
}

#[inline]
fn bits<const HI: u32, const LO: u32>(v: u32) -> u32 {
    (v >> LO) & ((1u32 << (HI - LO + 1)) - 1)
}

#[inline]
fn sign_extend<const WIDTH: u32>(v: u32) -> i64 {
    let shift = 64 - WIDTH;
    ((v as u64) << shift) as i64 >> shift
}

/// Decode the value a field holds (the REL addend).
pub(crate) fn read(field: Field, word: u32) -> i64 {
    let (lo, hi) = (word & 0xffff, word >> 16);
    match field {
        Field::None => 0,
        Field::Word => word as i32 as i64,
        Field::Prel31 => sign_extend::<31>(word),
        Field::ArmBranch => sign_extend::<24>(word & 0x00ff_ffff) << 2,
        Field::ArmMov => sign_extend::<16>((bits::<19, 16>(word) << 12) | bits::<11, 0>(word)),
        Field::ArmLdc => {
            let value = i64::from(word & 0xff) << 2;
            if bit::<23>(word) == 0 { -value } else { value }
        }
        Field::ThumbBranch25 => {
            let s = bit::<10>(lo);
            let i1 = 1 ^ bit::<13>(hi) ^ s;
            let i2 = 1 ^ bit::<11>(hi) ^ s;
            let v = (s << 24) | (i1 << 23) | (i2 << 22) | (bits::<9, 0>(lo) << 12) | (bits::<10, 0>(hi) << 1);
            sign_extend::<25>(v)
        }
        Field::ThumbBranch21 => {
            let v = (bit::<10>(lo) << 20)
                | (bit::<11>(hi) << 19)
                | (bit::<13>(hi) << 18)
                | (bits::<5, 0>(lo) << 12)
                | (bits::<10, 0>(hi) << 1);
            sign_extend::<21>(v)
        }
        Field::ThumbMov => {
            let v = (bits::<3, 0>(lo) << 12) | (bit::<10>(lo) << 11) | (bits::<14, 12>(hi) << 8) | bits::<7, 0>(hi);
            sign_extend::<16>(v)
        }
        Field::ThumbBranch12 => sign_extend::<11>(lo & 0x7ff) << 1,
        Field::ThumbBranch9 => sign_extend::<8>(lo & 0xff) << 1,
        // An address byte: the addend is the byte the assembler left, as
        // lld reads it.
        Field::ThumbImm8 => i64::from(lo & 0xff),
        Field::Half => sign_extend::<16>(lo),
        Field::Byte => sign_extend::<8>(word & 0xff),
        Field::Pc(pc) => pc.read(word),
    }
}

/// `function`, or the lowest address a PREL31 field at `at` can name when
/// `function` is below it.
pub const fn in_reach(function: u64, at: u64) -> u64 {
    let below = (function.wrapping_sub(at) as i32) < -0x4000_0000;
    if below { (at as u32).wrapping_sub(0x4000_0000) as u64 } else { function }
}

/// The first word of an unwind index row while the table is unsorted: bit 31,
/// which every finished row leaves clear, marks an offset PREL31 cannot hold.
/// Sorting moves the row, which can bring its function back into reach.
pub fn unsorted_row(offset: i32) -> u32 {
    let low = offset as u32 & 0x7fff_ffff;
    if sign_extend::<31>(low) as i32 == offset { low } else { low | 0x8000_0000 }
}

/// The offset [`unsorted_row`] wrote.
pub fn unsorted_row_offset(word: u32) -> i32 {
    (((word << 1) as i32) >> 1) ^ (word & 0x8000_0000) as i32
}

/// Store `val` in the field of `word`, keeping every other bit.
pub fn write(field: Field, word: u32, val: u32) -> u32 {
    let (lo, hi) = (word & 0xffff, word >> 16);
    let thumb = |lo: u32, hi: u32| (lo & 0xffff) | (hi << 16);
    match field {
        Field::None => word,
        Field::Word => val,
        Field::Prel31 => (word & 0x8000_0000) | (val & 0x7fff_ffff),
        Field::ArmBranch => (word & 0xff00_0000) | bits::<25, 2>(val),
        Field::ArmMov => (word & 0xfff0_f000) | (bits::<15, 12>(val) << 16) | bits::<11, 0>(val),
        Field::ArmLdc => {
            let up = u32::from(val as i32 >= 0) << 23;
            (word & 0xff7f_ff00) | up | ((val as i32).unsigned_abs() >> 2 & 0xff)
        }
        Field::ThumbBranch25 => {
            let s = bit::<24>(val);
            let j1 = (1 ^ bit::<23>(val)) ^ s;
            let j2 = (1 ^ bit::<22>(val)) ^ s;
            thumb(
                (lo & 0xf800) | (s << 10) | bits::<21, 12>(val),
                (hi & 0xd000) | (j1 << 13) | (j2 << 11) | bits::<11, 1>(val),
            )
        }
        Field::ThumbBranch21 => thumb(
            (lo & 0xfbc0) | (bit::<20>(val) << 10) | bits::<17, 12>(val),
            (hi & 0xd000) | (bit::<18>(val) << 13) | (bit::<19>(val) << 11) | bits::<11, 1>(val),
        ),
        Field::ThumbMov => thumb(
            (lo & 0xfbf0) | (bit::<11>(val) << 10) | bits::<15, 12>(val),
            (hi & 0x8f00) | (bits::<10, 8>(val) << 12) | bits::<7, 0>(val),
        ),
        Field::ThumbBranch12 => (word & 0xffff_f800) | bits::<11, 1>(val),
        Field::ThumbBranch9 => (word & 0xffff_ff00) | bits::<8, 1>(val),
        Field::ThumbImm8 => (word & 0xffff_ff00) | (val & 0xff),
        Field::Half => val & 0xffff,
        Field::Byte => val & 0xff,
        Field::Pc(pc) => pc.write(word, val),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_past_its_reach_names_the_lowest_address_it_can() {
        // A later row of a table exactly 1 GiB above its first code.
        assert_eq!(super::in_reach(0x1000_0000, 0x5000_0000), 0x1000_0000);
        assert_eq!(super::in_reach(0x1000_0000, 0x5000_0010), 0x1000_0010);
        assert_eq!(super::in_reach(0x5000_0008, 0x1000_0010), 0x5000_0008);
    }

    #[test]
    fn an_unsorted_row_keeps_an_offset_past_prel31() {
        for offset in [0, -4, 0x3fff_fffc, -0x4000_0000] {
            assert_eq!(unsorted_row(offset), offset as u32 & 0x7fff_ffff);
            assert_eq!(unsorted_row_offset(unsorted_row(offset)), offset);
        }
        for offset in [0x4000_0000, 0x4000_0008, -0x4000_0004] {
            assert_eq!(unsorted_row(offset) >> 31, 1);
            assert_eq!(unsorted_row_offset(unsorted_row(offset)), offset);
        }
    }

    #[test]
    fn fields_round_trip() {
        let cases: &[(Field, u32, &[i64])] = &[
            (Field::ArmBranch, 0xeb00_0000, &[-8, 0, 0x1ff_fffc, -0x200_0000]),
            (Field::ArmMov, 0xe300_0000, &[0, 0x1234, -1, -0x8000]),
            (Field::ArmLdc, 0xed10_1100, &[0, 4, -8, 0x3fc, -0x3fc]),
            (Field::ThumbBranch25, 0xd000_f000, &[-4, 2, 0xff_fffe, -0x100_0000]),
            (Field::ThumbBranch21, 0x8000_f000, &[-4, 2, 0xf_fffe, -0x10_0000]),
            (Field::ThumbMov, 0x0000_f240, &[0, 0x1234, -1, 0x7fff]),
            (Field::Prel31, 0x8000_0000, &[0, -4, 0x3fff_fffc]),
            (Field::ThumbBranch12, 0xe000, &[-4, 0x7fe]),
            (Field::ThumbBranch9, 0xd000, &[-4, 0xfe]),
            (Field::ThumbImm8, 0x2000, &[0, 0x7f, 0xff]),
            (Field::Half, 0, &[0, -1, 0x7fff, -0x8000]),
            (Field::Byte, 0, &[0, -1, 0x7f, -0x80]),
        ];
        for &(field, base, values) in cases {
            for &v in values {
                let w = write(field, base, v as u32);
                assert_eq!(read(field, w), v, "{field:?} {v:#x}");
            }
        }
        // `bl .` as gas assembles it: an addend of -4 in both encodings.
        assert_eq!(read(Field::ThumbBranch25, 0xfffe_f7ff), -4);
        assert_eq!(read(Field::ArmBranch, 0xebff_fffe), -8);
    }
}
