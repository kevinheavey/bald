//! A re-placing patch's debug sections: each changed object's contributions
//! appended to the debug sections it adds to, relocated, and its old compile
//! units and address ranges emptied, so a debugger sees one description of
//! each function.

use bald_binary_read::endian::{ByteOrder, Le};
mod jumps;
pub mod rewrite;
mod types;

use bald_elf_replace_elf::{u16_at, u32_at};
use bald_elf_replace_object::Object;
use bald_elf_replace_reloc::{Context, Paired, Target};
use bald_elf_types::{
    EM_AARCH64, EM_RISCV, R_AARCH64_ABS32, R_AARCH64_ABS64, R_AARCH64_NONE, R_AARCH64_TLS_DTPREL64, R_RISCV_32,
    R_RISCV_64, R_RISCV_NONE, R_RISCV_SET_ULEB128, R_RISCV_SUB_ULEB128, R_RISCV_TLS_DTPREL32, R_RISCV_TLS_DTPREL64,
    R_X86_64_32, R_X86_64_64, R_X86_64_DTPOFF32, R_X86_64_DTPOFF64, R_X86_64_NONE,
};

/// A thread-local variable's offset in a RISC-V debug location is
/// measured from this far into its block.
const RISCV_DTP_BIAS: u64 = 0x800;

/// The x86-64 relocation type that fills a debug field as `kind` does in
/// an object of `machine`: an address or an offset in a section, of four
/// bytes or eight, or an offset in the thread-local block.
fn field_kind(machine: u16, kind: u32) -> Result<u32, String> {
    let known = match (machine, kind) {
        (EM_AARCH64, R_AARCH64_NONE) | (EM_RISCV, R_RISCV_NONE) => R_X86_64_NONE,
        (EM_AARCH64, R_AARCH64_ABS32) | (EM_RISCV, R_RISCV_32) => R_X86_64_32,
        (EM_AARCH64, R_AARCH64_ABS64) | (EM_RISCV, R_RISCV_64) => R_X86_64_64,
        (EM_AARCH64, R_AARCH64_TLS_DTPREL64) | (EM_RISCV, R_RISCV_TLS_DTPREL64) => R_X86_64_DTPOFF64,
        (EM_RISCV, R_RISCV_TLS_DTPREL32) => R_X86_64_DTPOFF32,
        (EM_AARCH64 | EM_RISCV, other) => return Err(format!("debug relocation type {other} is not re-placed")),
        (_, kind) => kind,
    };
    Ok(known)
}

/// One object's bytes in a debug section: where they start, how many.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contribution {
    section: Vec<u8>,
    offset: u64,
    size: u64,
}

/// The debug sections a patch may change: those whose contributions only
/// their own object's units refer to.
pub(crate) fn supported(name: &[u8]) -> bool {
    matches!(
        name,
        b".debug_info"
            | b".debug_abbrev"
            | b".debug_line"
            | b".debug_line_str"
            | b".debug_str"
            | b".debug_ranges"
            | b".debug_rnglists"
            | b".debug_loc"
            | b".debug_loclists"
            | b".debug_aranges"
            | b".debug_str_offsets"
            | b".debug_addr"
            | b".debug_frame"
            | b".debug_macro"
            | b".debug_macinfo"
            | b".debug_gnu_pubnames"
            | b".debug_gnu_pubtypes"
            | b".debug_pubnames"
            | b".debug_pubtypes"
    )
}

/// The value a full link writes for a reference to a discarded section, as
/// `bald-output-apply-routing` chooses it.
fn tombstone(section: &[u8], lld: bool) -> u64 {
    u64::from(section == b".debug_ranges" || lld && section == b".debug_loc")
}

/// What a debug relocation's symbol is.
pub(crate) enum Resolved {
    /// An address in the patched image.
    Address(u64),
    /// An offset in an output debug section, where its object's
    /// contribution to it starts, plus the symbol's value.
    Offset(u64),
    /// A section the patch dropped.
    Discarded,
}

/// Relocate an object's debug section `index` copied to `bytes`, its symbols
/// resolved by `resolve`. `tls` is the image's thread-local block, which a
/// thread-local variable's location is an offset in.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub(crate) fn relocate(
    par: &bald_par::Par,
    object: &Object<'_>,
    index: usize,
    bytes: &mut [u8],
    resolve: &dyn Fn(usize) -> Result<Resolved, String>,
    tls: Option<u64>,
    lld: bool,
    dead_reloc: &[(String, u64)],
) -> Result<(), String> {
    let name = object.section_name(index);
    let relocations = object.relocations_of(par, index);
    let mut discarded = false;
    let riscv = object.elf.header.machine == EM_RISCV;
    // RISC-V leaves the distance between two labels to the link, as one
    // label set or added and the other subtracted in the same field.
    let context = Context { pie: false, shared: false, relax: false, lld, thread_pointer: None };
    let (mut paired, mut dead_set) = (Paired::default(), None);
    for rela in &relocations {
        let at = usize::try_from(rela.offset).map_err(|_| "bad debug relocation")?;
        let resolved = resolve(rela.sym as usize)?;
        let mut value = match resolved {
            Resolved::Address(address) | Resolved::Offset(address) => address.wrapping_add(rela.addend as u64),
            Resolved::Discarded => {
                discarded = true;
                dead_reloc
                    .iter()
                    .rev()
                    .find(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, name))
                    .map_or_else(|| tombstone(name, lld), |(_, value)| *value)
            }
        };
        if riscv && bald_elf_replace_reloc_riscv64::is_difference(rela.kind) {
            let dead = matches!(resolved, Resolved::Discarded);
            // A length set from a dropped section is the value that marks
            // it, whatever would be subtracted.
            if rela.kind == R_RISCV_SUB_ULEB128 && dead_set.take() == Some(rela.offset) {
                continue;
            }
            if rela.kind == R_RISCV_SET_ULEB128 {
                if dead && value > 0x7f {
                    return Err("a dropped section's mark may not fit a debug length".into());
                }
                dead_set = dead.then_some(rela.offset);
                paired.sets.insert(rela.offset, value);
            }
            let target = Target { address: value, ..Target::default() };
            bald_elf_replace_reloc_riscv64::apply(bytes, 0, (rela.kind, rela.offset, 0), &target, &context, &paired)?;
            continue;
        }
        let kind = field_kind(object.elf.header.machine, rela.kind)?;
        let thread_local = matches!(kind, R_X86_64_DTPOFF64 | R_X86_64_DTPOFF32);
        if thread_local && let Resolved::Address(_) = resolved {
            let block = tls.ok_or("a thread-local location without a thread-local block")?;
            value = value.wrapping_sub(block).wrapping_sub(if riscv { RISCV_DTP_BIAS } else { 0 });
        }
        match kind {
            R_X86_64_NONE => {}
            R_X86_64_DTPOFF32 | R_X86_64_32 => {
                let field = if thread_local {
                    i32::try_from(value as i64).map_err(|_| "a TLS offset is out of range")?.to_le_bytes()
                } else {
                    u32::try_from(value).map_err(|_| "a debug offset is out of range")?.to_le_bytes()
                };
                bytes.get_mut(at..at + 4).ok_or("a debug relocation is outside its section")?.copy_from_slice(&field);
            }
            R_X86_64_DTPOFF64 | R_X86_64_64 => bytes
                .get_mut(at..at + 8)
                .ok_or("a debug relocation is outside its section")?
                .copy_from_slice(&value.to_le_bytes()),
            other => return Err(format!("debug relocation type {other} is not re-placed")),
        }
    }
    if discarded
        && !lld
        && name == b".debug_loc"
        && !dead_reloc.iter().any(|(pattern, _)| bald_symbol_pattern::matches_glob(pattern, name))
        && let Some(source) = object.elf.bytes(index)
    {
        let _ = bald_dwarf_read::locations::preserve_live_rows(
            source,
            bytes,
            bald_dwarf_read::locations::AddressWidth::Bits64,
            false,
            relocations.iter().filter(|r| r.kind != R_X86_64_NONE).map(|r| r.offset),
        );
    }
    Ok(())
}

/// The abbreviation table an emptied unit uses. Both entries are a compile
/// unit with no children: code 1 has one attribute (`DW_AT_lo_user`) whose
/// block is the rest of the unit, and code 2 none, for a unit with no byte
/// to spare. Zeros after the entry would be null entries that end no list
/// of children, which readelf warns of. Code 3 is a jump's unit (`jumps`):
/// `DW_AT_stmt_list`, `DW_AT_low_pc` and, as a size, `DW_AT_high_pc`.
pub(crate) const EMPTY_ABBREVIATIONS: [u8; 25] =
    [1, 0x11, 0, 0x80, 0x40, 0x09, 0, 0, 2, 0x11, 0, 0, 0, 3, 0x11, 0, 0x10, 0x17, 0x11, 0x01, 0x12, 0x06, 0, 0, 0];

/// Fill `rest`, all of a unit past its entry's code, as one block: its
/// length in LEB128, padded to five bytes where it takes more than one.
fn empty_block(rest: &mut [u8]) {
    rest.fill(0);
    let short = rest.len() <= 0x80;
    let digits = if short { 1 } else { 5 };
    let mut length = rest.len() - digits;
    for (i, digit) in rest[..digits].iter_mut().enumerate() {
        *digit = (length & 0x7f) as u8 | if i + 1 < digits { 0x80 } else { 0 };
        length >>= 7;
    }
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
pub(crate) fn empty_units(info: &mut [u8], abbreviations: u32) -> Result<(), String> {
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
        let (code, rest) = unit[entries..].split_first_mut().ok_or("a unit is truncated")?;
        *code = if rest.is_empty() { 2 } else { 1 };
        if !rest.is_empty() {
            empty_block(rest);
        }
        Ok(())
    })
}

/// Empty every address-range set of `aranges`, a contribution to
/// `.debug_aranges`: each tuple before the terminator covers one byte at
/// address zero, as a full link leaves the ranges of code it drops. A
/// terminator before the end of its set makes LLVM's symbolizers warn.
pub(crate) fn empty_ranges(aranges: &mut [u8]) -> Result<(), String> {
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
pub(crate) fn empty_frames(frames: &mut [u8]) -> Result<(), String> {
    edit_records(frames, RecordKind::Frame, |frame, _| {
        // A common information entry's identifier is all ones; a frame
        // description has its entry's offset there, then where its code
        // starts and how long it is.
        if u32_at(frame, 4) != Some(u32::MAX) {
            frame.get_mut(16..24).ok_or("a frame description is truncated")?.fill(0);
        }
        Ok(())
    })
}

/// Empty every name set of a contribution to `.debug_pubnames` and its
/// kin: what follows a set's header becomes its terminator, so that no
/// name leads to a unit the patch emptied.
pub(crate) fn empty_names(names: &mut [u8]) -> Result<(), String> {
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
        empty_frames(&mut frames).unwrap();
        assert_eq!(frames[..32], before[..32]);
        assert_eq!(frames[32..40], [0; 8]);
        assert_eq!(frames[40..56], before[40..56]);
        assert_eq!(frames[56..64], [0; 8]);
        assert!(empty_frames(&mut frames[..30]).is_err());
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
        assert_eq!(info, [12, 0, 0, 0, 4, 0, 0x40, 0, 0, 0, 8, 1, 3, 0, 0, 0]);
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
        assert_eq!(info[..14], [20, 0, 0, 0, 5, 0, 1, 8, 0x40, 0, 0, 0, 1, 10]);
        assert_eq!(info[14..], [0; 10]);
        assert!(empty_units(&mut split_type.clone(), 0x40).is_err());
    }

    #[test]
    fn an_emptied_unit_is_one_block_to_its_end() {
        for size in [1usize, 2, 0x7f, 0x80, 0x81, 0x84, 0x85, 0x4000, 0x20_0000] {
            let mut rest = vec![0xff; size];
            empty_block(&mut rest);
            let digits = 1 + rest.iter().position(|byte| byte & 0x80 == 0).unwrap();
            let length = rest[..digits].iter().rev().fold(0, |n, &byte| n << 7 | usize::from(byte & 0x7f));
            assert_eq!(digits + length, size);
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
