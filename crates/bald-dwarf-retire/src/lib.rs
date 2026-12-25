//! What a relink that adds an object's new debug information does with the
//! old: units, address ranges, frames and names that stay in the file but
//! describe nothing, and units for the jumps that moved functions leave.
use bald_binary_read::endian::{ByteOrder, Le};
use bald_binary_read::{read_u16_le as u16_at, read_u32_le as u32_at};
pub mod jumps;

/// The bytes of an address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    Four,
    Eight,
}

impl Width {
    pub fn bytes(self) -> usize {
        match self {
            Self::Four => 4,
            Self::Eight => 8,
        }
    }
}

/// The debug sections whose old contributions are emptied. Others are only
/// read where one of these points into them.
pub const EMPTIED: [&[u8]; 7] = [
    b".debug_info",
    b".debug_aranges",
    b".debug_frame",
    b".debug_gnu_pubnames",
    b".debug_gnu_pubtypes",
    b".debug_pubnames",
    b".debug_pubtypes",
];

/// The debug sections a relink can add to: those whose contributions only
/// their own object's units refer to.
pub fn supported(name: &[u8]) -> bool {
    EMPTIED.contains(&name)
        || matches!(
            name,
            b".debug_abbrev"
                | b".debug_line"
                | b".debug_line_str"
                | b".debug_str"
                | b".debug_ranges"
                | b".debug_rnglists"
                | b".debug_loc"
                | b".debug_loclists"
                | b".debug_str_offsets"
                | b".debug_addr"
                | b".debug_macro"
                | b".debug_macinfo"
        )
}

/// Empty a contribution to `section`, one of `EMPTIED`. `abbreviations` is
/// where the image has `EMPTY_ABBREVIATIONS`.
pub fn empty(section: &[u8], bytes: &mut [u8], abbreviations: u32, width: Width) -> Result<(), String> {
    match section {
        b".debug_info" => empty_units(bytes, abbreviations),
        b".debug_aranges" => empty_ranges(bytes),
        b".debug_frame" => empty_frames(bytes, width),
        _ => empty_names(bytes),
    }
}

/// The abbreviation table an emptied unit uses. Codes 1, 2 and 4 are a
/// compile unit with no children. Code 1 has a name (`GONE`), as `abidw`
/// aborts at a second unit without one, and then an attribute
/// (`DW_AT_lo_user`) whose block is the rest of the unit. A unit too short
/// for the name has code 4, with the block only, and one with no byte to
/// spare code 2. Zeros after the entry would be null entries that end no list
/// of children, which readelf warns of. Code 3 is a jump's unit (`jumps`):
/// `DW_AT_name`, `DW_AT_stmt_list`, `DW_AT_low_pc` and, as a size,
/// `DW_AT_high_pc`.
#[rustfmt::skip]
pub const EMPTY_ABBREVIATIONS: [u8; 37] = [
    1, 0x11, 0, 0x03, 0x08, 0x80, 0x40, 0x09, 0, 0,
    2, 0x11, 0, 0, 0,
    3, 0x11, 0, 0x03, 0x08, 0x10, 0x17, 0x11, 0x01, 0x12, 0x06, 0, 0,
    4, 0x11, 0, 0x80, 0x40, 0x09, 0, 0,
    0,
];
const GONE: &[u8] = b"<gone>\0";

/// Fill `entry`, all of a unit past its header, with one entry.
fn empty_entry(entry: &mut [u8]) -> Result<(), String> {
    let (code, rest) = entry.split_first_mut().ok_or("a unit is truncated")?;
    if rest.is_empty() {
        *code = 2;
        return Ok(());
    }
    if rest.len() <= GONE.len() {
        *code = 4;
        return empty_block(rest);
    }
    *code = 1;
    let (name, rest) = rest.split_at_mut(GONE.len());
    name.copy_from_slice(GONE);
    empty_block(rest)
}

/// Fill `rest` as one block: its length in LEB128, padded to four bytes
/// where it takes more than one. `debugedit` takes any number of five for
/// too large.
fn empty_block(rest: &mut [u8]) -> Result<(), String> {
    let digits = if rest.len() <= 0x80 { 1 } else { 4 };
    let mut length = rest.len() - digits;
    if length >> (7 * digits) != 0 {
        return Err("a debug information unit is too long to empty".into());
    }
    rest.fill(0);
    for (i, digit) in rest[..digits].iter_mut().enumerate() {
        *digit = (length & 0x7f) as u8 | if i + 1 < digits { 0x80 } else { 0 };
        length >>= 7;
    }
    Ok(())
}

const DW_UT_COMPILE: u8 = 1;
const DW_UT_PARTIAL: u8 = 3;
const DW_UT_SKELETON: u8 = 4;

enum RecordKind {
    Unit,
    Ranges,
    Frame,
    Names,
}

/// Visit each DWARF32 record, including its four-byte length field. The
/// encoded length and `minimum` both exclude that field. Keep the contribution
/// offset for range sets whose tuples are aligned relative to the section.
fn edit_records(
    bytes: &mut [u8],
    kind: RecordKind,
    mut edit: impl FnMut(&mut [u8], usize) -> Result<(), String>,
) -> Result<(), String> {
    let (minimum, overrun) = match kind {
        RecordKind::Unit => (8, "a unit overruns its contribution"),
        RecordKind::Ranges => (8, "a range set overruns its contribution"),
        RecordKind::Frame => (4, "a frame entry overruns its contribution"),
        RecordKind::Names => (10, "a name set overruns its contribution"),
    };
    let mut at = 0;
    while let Some(length) = u32_at(bytes, at) {
        if length == u32::MAX {
            return Err("64-bit DWARF is not re-placed".into());
        }
        let length = length as usize;
        let end = at + 4 + length;
        if length < minimum || end > bytes.len() {
            return Err(overrun.into());
        }
        edit(&mut bytes[at..end], at)?;
        at = end;
    }
    Ok(())
}

/// Empty every unit of `info`, a contribution to `.debug_info`: each keeps
/// its length and version, names the table at `abbreviations`, and holds
/// one childless compile-unit entry that takes up all of it.
pub fn empty_units(info: &mut [u8], abbreviations: u32) -> Result<(), String> {
    edit_records(info, RecordKind::Unit, |unit, _| {
        let version = u16_at(unit, 4).ok_or("a unit is truncated")?;
        let (abbrev_at, entries) = match version {
            2..=4 => (6, 11),
            5 => {
                match unit[6] {
                    DW_UT_COMPILE | DW_UT_PARTIAL => {}
                    // `-gsplit-dwarf`: the rest of the unit is in a `.dwo` file, found by the ID after the
                    // header. An ordinary unit has no ID there, so the emptied one names no such file.
                    DW_UT_SKELETON => unit[6] = DW_UT_COMPILE,
                    _ => return Err("type units are not re-placed".into()),
                }
                (8, 12)
            }
            _ => return Err("an unknown DWARF version".into()),
        };
        if entries >= unit.len() {
            return Err("a unit is truncated".into());
        }
        Le::put_at::<u32>(unit, abbrev_at, abbreviations);
        empty_entry(&mut unit[entries..])
    })
}

/// Empty every address-range set of `aranges`, a contribution to
/// `.debug_aranges`: each tuple before the terminator covers one byte at
/// address zero, as a full link leaves the ranges of code it drops. A
/// terminator before the end of its set makes LLVM's symbolizers warn.
pub fn empty_ranges(aranges: &mut [u8]) -> Result<(), String> {
    edit_records(aranges, RecordKind::Ranges, |set, at| {
        let tuple = 2 * usize::from(set[10]).max(1);
        let first = (at + 12).div_ceil(tuple) * tuple - at;
        let start = first.min(set.len());
        let tuples = &mut set[start..];
        tuples.fill(0);
        let before = tuples.len().saturating_sub(tuple);
        for tuple in tuples[..before].chunks_exact_mut(tuple) {
            tuple[tuple.len() / 2] = 1;
        }
        Ok(())
    })
}

/// Give every frame description of a contribution to `.debug_frame` an
/// empty address range: the code it described went or moved.
pub fn empty_frames(frames: &mut [u8], width: Width) -> Result<(), String> {
    edit_records(frames, RecordKind::Frame, |frame, _| {
        // A common information entry's identifier is all ones; a frame
        // description has its entry's offset there, then where its code
        // starts and how long it is.
        if u32_at(frame, 4) != Some(u32::MAX) {
            frame.get_mut(8 + width.bytes()..8 + 2 * width.bytes()).ok_or("a frame description is truncated")?.fill(0);
        }
        Ok(())
    })
}

/// Empty every name set of a contribution to `.debug_pubnames` and its
/// kin: what follows a set's header becomes its terminator, so that no
/// name leads to a unit the patch emptied.
pub fn empty_names(names: &mut [u8]) -> Result<(), String> {
    edit_records(names, RecordKind::Names, |set, _| {
        set[14..].fill(0);
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emptied_frame_descriptions_cover_no_code() {
        // A common entry, then two descriptions of 0x40 and 0x80 bytes.
        let mut frames = vec![12, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 4, 0, 1, 0x78, 0x10, 0, 0, 0];
        for range in [0x40u64, 0x80] {
            frames.extend_from_slice(&[20, 0, 0, 0, 0, 0, 0, 0]);
            frames.extend_from_slice(&0x1000u64.to_le_bytes());
            frames.extend_from_slice(&range.to_le_bytes());
        }
        let before = frames.clone();
        empty_frames(&mut frames, Width::Eight).unwrap();
        assert_eq!(frames[..32], before[..32]);
        assert_eq!(frames[32..40], [0; 8]);
        assert_eq!(frames[40..56], before[40..56]);
        assert_eq!(frames[56..64], [0; 8]);
        assert!(empty_frames(&mut frames[..30], Width::Eight).is_err());
    }

    #[test]
    fn an_emptied_name_set_keeps_its_header_and_names_nothing() {
        let mut sets = Vec::new();
        for name in [b"first".as_slice(), b"second_name"] {
            let length = 10 + 4 + 1 + name.len() + 1 + 4;
            sets.extend_from_slice(&(length as u32).to_le_bytes());
            sets.extend_from_slice(&[2, 0, 0x40, 0, 0, 0, 0x80, 0, 0, 0]);
            sets.extend_from_slice(&[0x2a, 0, 0, 0, 0x30]);
            sets.extend_from_slice(name);
            sets.extend_from_slice(&[0, 0, 0, 0, 0]);
        }
        let before = sets.clone();
        empty_names(&mut sets).unwrap();
        assert_eq!(sets[..14], before[..14]);
        assert!(sets[14..before.len() / 2 - 3].iter().all(|&byte| byte == 0));
        assert_eq!(u32_at(&sets, 14), Some(0));
        assert!(empty_names(&mut sets[..20]).is_err());
    }

    #[test]
    fn emptied_units_keep_their_length() {
        // A DWARF 4 unit: length 12, version 4, abbrev 0, address size 8,
        // then entries.
        let mut info = vec![12, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 5, 6, 7, 8, 9];
        empty_units(&mut info, 0x40).unwrap();
        assert_eq!(info, [12, 0, 0, 0, 4, 0, 0x40, 0, 0, 0, 8, 4, 3, 0, 0, 0]);
        // One with room for an entry's code only.
        let mut info = vec![8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 5];
        empty_units(&mut info, 0x40).unwrap();
        assert_eq!(info[10..], [8, 2]);
    }

    #[test]
    fn an_emptied_skeleton_unit_names_no_split_file() {
        // Version 5, type 4, address size 8, abbreviations at 0, the ID of a `.dwo` file, then entries.
        let mut info = vec![20, 0, 0, 0, 5, 0, 4, 8, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 9, 9];
        let split_type = [&info[..6], &[6], &info[7..]].concat();
        empty_units(&mut info, 0x40).unwrap();
        assert_eq!(info[..13], [20, 0, 0, 0, 5, 0, 1, 8, 0x40, 0, 0, 0, 1]);
        assert_eq!(info[13..], *b"<gone>\0\x03\0\0\0");
        assert!(empty_units(&mut split_type.clone(), 0x40).is_err());
    }

    #[test]
    fn an_emptied_unit_is_one_block_to_its_end() {
        for size in [1usize, 2, 0x7f, 0x80, 0x81, 0x84, 0x85, 0x4000, 0x20_0000] {
            let mut rest = vec![0xff; size];
            empty_block(&mut rest).unwrap();
            let digits = 1 + rest.iter().position(|byte| byte & 0x80 == 0).unwrap();
            let length = rest[..digits].iter().rev().fold(0, |n, &byte| n << 7 | usize::from(byte & 0x7f));
            assert_eq!(digits + length, size);
            assert!(digits <= 4);
            assert!(rest[digits..].iter().all(|&byte| byte == 0));
        }
    }

    #[test]
    fn emptied_range_sets_end_at_once() {
        let mut set = vec![0u8; 4 + 44];
        set[0] = 44;
        set[4] = 2;
        set[10] = 8;
        for (i, byte) in set.iter_mut().enumerate().skip(16) {
            *byte = i as u8;
        }
        empty_ranges(&mut set).unwrap();
        assert_eq!(set[16..32], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]);
        assert!(set[32..].iter().all(|&b| b == 0));
        assert_eq!(set[10], 8);
    }
}
