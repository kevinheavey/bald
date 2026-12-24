//! DWARF frames in Mach-O's `__TEXT,__eh_frame`: which functions they
//! describe, for the compact entries that defer to them, and the padding
//! that keeps the section walkable. `bald-macho-unwind-table` writes the
//! compact entries themselves.

use bald_binary_read::endian::Endian;

/// An external UNSIGNED field holds an addend. A section definition needs
/// both its output placement and the input address it is relative to.
/// In a zero-based image, offset zero is a real address, so an absent
/// placement must stay absent.
#[inline(always)]
pub fn symbol_offset(
    symbol: &bald_macho_types::Nlist64,
    bytes: &[u8],
    field: usize,
    base: u64,
    placement: impl FnOnce() -> Option<(u64, u64)>,
) -> Option<u64> {
    if !symbol.is_defined_sect() {
        return None;
    }
    let addend = bald_binary_read::read_u64_le(bytes, field)?;
    let (out, input) = placement()?;
    let addr = out.wrapping_add(symbol.n_value.wrapping_add(addend).wrapping_sub(input));
    addr.checked_sub(base)
}

/// An FDE in the output `__eh_frame`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fde {
    /// The function it describes: `pc_begin`.
    pub address: u64,
    /// Its offset in `__eh_frame`.
    pub offset: u32,
    /// The function's length: `pc_range`.
    pub length: u64,
}

/// Each function's FDE within `__eh_frame`, in section order.
///
/// A compact-unwind entry in DWARF mode (`*_MODE_DWARF`) carries the offset of
/// the function's FDE in the low 24 bits of its encoding, and the compiler
/// leaves that field zero — it cannot know where the FDEs will land. The
/// linker has to fill it in.
///
/// `eh` is the relocated section content and `eh_addr` its virtual address.
/// Malformed input is skipped rather than reported: this augments unwind data
/// that is already optional, so a section we cannot parse should cost missing
/// entries, not the link.
pub fn fde_offsets(eh: &[u8], eh_addr: u64) -> Vec<Fde> {
    // FDE pointer encoding per CIE, by the CIE's offset in the section, in
    // section order. Mach-O keeps one CIE per object, so a large link has
    // thousands: FDEs find theirs by binary search.
    let mut cie_enc: Vec<(usize, u8)> = Vec::new();
    let mut out: Vec<Fde> = Vec::new();
    for entry in bald_eh_frame_read::records(eh, Endian::Little) {
        // Each input __eh_frame section may carry its own zero terminator,
        // and the output concatenates several such sections (plus alignment
        // padding). A zero therefore ends one contribution, not the synthetic
        // output section: skip it and look for the next CIE.
        let record = match entry {
            Ok(bald_eh_frame_read::Entry::Terminator { .. }) => continue,
            Ok(bald_eh_frame_read::Entry::Record(record)) => record,
            Err(_) => break,
        };
        // 64-bit DWARF lengths do not occur in Mach-O unwind sections.
        if record.format() != bald_eh_frame_read::Format::Dwarf32 {
            break;
        }
        if record.is_cie() {
            if let Some(enc) = parse_cie_fde_encoding(record.body()) {
                cie_enc.push((record.offset(), enc));
            }
        } else {
            // The CIE pointer is the distance back from this field.
            let cie_distance = usize::try_from(record.id()).ok();
            let cie_at = cie_distance.and_then(|distance| record.id_offset().checked_sub(distance));
            if let Some(cie_at) = cie_at
                // Contributions normally put a CIE directly before its FDEs.
                // Older CIE references remain valid and use the full lookup.
                && let Some(&(_, enc)) = cie_enc
                    .last()
                    .filter(|&&(offset, _)| offset == cie_at)
                    .or_else(|| {
                        cie_enc.binary_search_by_key(&cie_at, |&(o, _)| o)
                            .ok().map(|index| &cie_enc[index])
                    })
            {
                let at = record.id_offset() + 4;
                if let Some(address) = read_encoded(eh, at, enc, eh_addr) {
                    let Ok(offset) = u32::try_from(record.offset()) else {
                        break;
                    };
                    // `pc_range` has `pc_begin`'s format, as a plain value.
                    let length = encoded_size(enc)
                        .and_then(|size| read_encoded(eh, at + size, enc & 0x0f, eh_addr))
                        .unwrap_or(0);
                    out.push(Fde { address, offset, length });
                }
            }
        }
    }
    out
}

/// The `R` augmentation byte of a CIE: how its FDEs encode `pc_begin`.
/// `body` starts at the version byte. Returns None unless the CIE has a `z`
/// augmentation, which is the only form that describes its own encodings.
fn parse_cie_fde_encoding(body: &[u8]) -> Option<u8> {
    cie_encodings(body)?.fde
}

/// How a CIE's FDEs encode their pointers.
pub struct CieEncodings {
    /// Personality pointer offset in the CIE body, and its encoding.
    pub personality: Option<(usize, u8)>,
    /// `pc_begin` and `pc_range`, from the `R` augmentation.
    pub fde: Option<u8>,
    /// The LSDA pointer in each FDE's augmentation data, from `L`.
    pub lsda: Option<u8>,
}

/// The pointer encodings a CIE names. `body` starts at the version byte.
/// Returns None unless the CIE has a `z` augmentation, which is the only
/// form that describes its own encodings.
pub fn cie_encodings(body: &[u8]) -> Option<CieEncodings> {
    let mut i = 0usize;
    let version = *body.first()?;
    i += 1;
    let aug_start = i;
    while *body.get(i)? != 0 {
        i += 1;
    }
    let aug = &body[aug_start..i];
    i += 1;
    if !aug.starts_with(b"z") {
        return None;
    }
    uleb(body, &mut i)?; // code alignment factor
    sleb(body, &mut i)?; // data alignment factor
    if version == 1 {
        i += 1; // return address register, one byte in version 1
    } else {
        uleb(body, &mut i)?;
    }
    let aug_len = usize::try_from(uleb(body, &mut i)?).ok()?;
    let aug_end = i.checked_add(aug_len)?;
    let mut encodings = CieEncodings { personality: None, fde: None, lsda: None };
    for c in &aug[1..] {
        match c {
            b'L' => {
                encodings.lsda = Some(*body.get(i)?);
                i += 1;
            }
            b'R' => {
                encodings.fde = Some(*body.get(i)?);
                i += 1;
            }
            b'P' => {
                let enc = *body.get(i)?;
                i += 1;
                encodings.personality = Some((i, enc));
                i += encoded_size(enc)?;
            }
            b'S' | b'B' | b'G' => {}
            _ => break,
        }
        if i > aug_end {
            return None;
        }
    }
    Some(encodings)
}

/// Size in bytes of a DWARF pointer with this encoding, for fixed-width forms.
pub fn encoded_size(enc: u8) -> Option<usize> {
    match enc & 0x0f {
        0x00 | 0x04 | 0x0c => Some(8), // absptr, udata8, sdata8
        0x02 | 0x0a => Some(2),        // udata2, sdata2
        0x03 | 0x0b => Some(4),        // udata4, sdata4
        _ => None,                     // LEB forms do not appear here
    }
}

/// Read a DWARF-encoded pointer at `at`, applying pc-relative adjustment.
fn read_encoded(d: &[u8], at: usize, enc: u8, sec_addr: u64) -> Option<u64> {
    let raw = read_number(d, at, enc)?;
    match enc & 0x70 {
        // Absolute signed encodings retain their encoded two's-complement bit
        // pattern, matching the DWARF pointer representation.
        0x00 => Some(raw.cast_unsigned()),
        0x10 => Some(sec_addr.wrapping_add(at as u64).wrapping_add_signed(raw)),
        _ => None,
    }
}

/// The number that a DWARF-encoded pointer at `at` stores.
fn read_number(d: &[u8], at: usize, enc: u8) -> Option<i64> {
    match enc & 0x0f {
        0x00 | 0x04 | 0x0c => bald_binary_read::read_i64_le(d, at),
        0x03 => Some(i64::from(bald_binary_read::read_u32_le(d, at)?)),
        0x0b => Some(i64::from(bald_binary_read::read_i32_le(d, at)?)),
        0x02 => Some(i64::from(bald_binary_read::read_u16_le(d, at)?)),
        0x0a => Some(i64::from(bald_binary_read::read_i16_le(d, at)?)),
        _ => None,
    }
}

fn uleb(d: &[u8], i: &mut usize) -> Option<u64> {
    bald_binary_read::leb128::read_uleb128(d, i).ok()
}

fn sleb(d: &[u8], i: &mut usize) -> Option<i64> {
    bald_binary_read::leb128::read_sleb128(d, i).ok()
}

/// The fewest bytes [`padding_cie`] can fill.
pub const PADDING_CIE_MIN: usize = 13;

/// Fill `gap` in `__eh_frame` with a CIE no FDE names, its instructions all
/// DW_CFA_nop. Zeros would read as a terminator, ending the section for
/// readers that walk it (debuggers, libunwind without a hint) before the
/// frames past the gap; stale records would still claim their functions.
/// False, changing nothing, if the gap is too small to hold one.
pub fn padding_cie(gap: &mut [u8]) -> bool {
    let Some(length) = gap.len().checked_sub(4).and_then(|length| u32::try_from(length).ok()) else {
        return false;
    };
    if gap.len() < PADDING_CIE_MIN || length == u32::MAX {
        return false;
    }
    gap.fill(0);
    gap[..4].copy_from_slice(&length.to_le_bytes());
    // id 0 (a CIE), version 1, no augmentation, code alignment 1, data
    // alignment -8, return address register 16.
    gap[8..PADDING_CIE_MIN].copy_from_slice(&[1, 0, 1, 0x78, 16]);
    true
}

/// Pad the gap each contribution starting at `starts` (sorted offsets into
/// `section`) leaves before the next: an incremental image gives each its
/// slack, and an input's own terminator or alignment leaves a few bytes.
/// The gap starts where the contribution's records, walked by their
/// lengths, end or a zero terminator stands. One too small for a CIE grows
/// the last record before it instead: trailing zeros there are DW_CFA_nop.
/// That can be an earlier contribution's, if this one is only a terminator.
/// The last contribution's gap runs to the end of the section, where a
/// terminator is right.
pub fn pad_contribution_gaps(section: &mut [u8], starts: &[usize]) {
    let mut last = None;
    let mut next = 1;
    while next < starts.len() {
        let end = starts[next].min(section.len());
        last = pad_gap(section, starts[next - 1], end, last);
        next += 1;
    }
}

/// Pad what the contribution at `start` leaves before `end`, if it is zero.
/// Takes the record that ends at `start`, if there is one, and returns the
/// one that then ends at `end`.
fn pad_gap(section: &mut [u8], start: usize, end: usize, before: LastRecord) -> LastRecord {
    let (at, last) = records_end(section, start, end, before);
    if at >= end {
        return last;
    }
    if !is_zero(&section[at..end]) {
        return None;
    }
    let gap = u32::try_from(end - at).ok()?;
    if padding_cie(&mut section[at..end]) {
        return Some((at, gap - 4));
    }
    let (record, length) = last?;
    let length = length.checked_add(gap).filter(|&length| length != u32::MAX)?;
    section[record..record + 4].copy_from_slice(&length.to_le_bytes());
    Some((record, length))
}

/// A record's offset and length field.
type LastRecord = Option<(usize, u32)>;

/// Where the records from `at` stop: at `end`, or at a word that no record
/// before it starts with. Also the last record, or `last` if there is none.
fn records_end(section: &[u8], mut at: usize, end: usize, mut last: LastRecord) -> (usize, LastRecord) {
    while let Some(length) = bald_binary_read::read_u32_le(section, at) {
        let next = at.saturating_add(4).saturating_add(length as usize);
        if length == 0 || length == u32::MAX || next > end {
            break;
        }
        last = Some((at, length));
        at = next;
    }
    (at, last)
}

fn is_zero(bytes: &[u8]) -> bool {
    for &byte in bytes {
        if byte != 0 {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn append_cie_and_fde(out: &mut Vec<u8>, function_offset: i32) -> u32 {
        let cie_at = out.len();
        // CIE: version 1, zR augmentation, pc_begin encoded as pcrel+sdata4.
        let cie_body = [1, b'z', b'R', 0, 1, 0x78, 30, 1, 0x1b, 0, 0, 0];
        out.extend_from_slice(&(4u32 + u32::try_from(cie_body.len()).unwrap()).to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&cie_body);

        let fde_at = out.len();
        out.extend_from_slice(&12u32.to_le_bytes());
        out.extend_from_slice(&u32::try_from(fde_at + 4 - cie_at).unwrap().to_le_bytes());
        let field_offset = i32::try_from(fde_at).unwrap() + 8;
        let delta = function_offset - field_offset;
        out.extend_from_slice(&delta.to_le_bytes());
        out.extend_from_slice(&4u32.to_le_bytes());
        u32::try_from(fde_at).unwrap()
    }

    #[test]
    fn a_contribution_of_only_a_terminator_hides_no_later_record() {
        let mut eh = Vec::new();
        append_cie_and_fde(&mut eh, 0x1000);
        // Pruning can leave an input nothing but its terminator.
        let empty = eh.len();
        eh.extend_from_slice(&[0; 8]);
        let second = eh.len();
        append_cie_and_fde(&mut eh, 0x2000);

        pad_contribution_gaps(&mut eh, &[0, empty, second]);

        let mut starts = Vec::new();
        let mut at = 0;
        while at < eh.len() {
            let length = bald_binary_read::read_u32_le(&eh, at).unwrap() as usize;
            assert_ne!(length, 0, "a terminator at {at} hides what follows");
            starts.push(at);
            at += 4 + length;
        }
        assert_eq!(at, eh.len());
        assert!(starts.contains(&second));
    }

    #[test]
    fn fde_scan_continues_after_input_terminators_and_padding() {
        let section_addr = 0x1_0000_0000;
        let mut eh = Vec::new();
        let first = append_cie_and_fde(&mut eh, 0x1000);
        // One input section's terminator followed by alignment padding.
        eh.extend_from_slice(&[0; 12]);
        let second = append_cie_and_fde(&mut eh, 0x2000);
        eh.extend_from_slice(&0u32.to_le_bytes());

        assert_eq!(
            fde_offsets(&eh, section_addr),
            vec![
                Fde { address: section_addr + 0x1000, offset: first, length: 4 },
                Fde { address: section_addr + 0x2000, offset: second, length: 4 }
            ]
        );
    }
}
