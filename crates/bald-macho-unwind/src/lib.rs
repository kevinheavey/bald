//! Build the `__TEXT,__unwind_info` section from resolved compact-unwind
//! entries. This is the format `libunwind` reads to unwind arm64 frames
//! (backtraces and C++ exception propagation).
//!
//! We emit "regular" second-level pages (full `(functionOffset, encoding)`
//! pairs) — simpler than the compressed form and equally valid. Personalities
//! and LSDAs are carried through so exception frames resolve their handlers.

use anyhow::{Context, Result, bail};
use bald_binary_read::endian::Endian;
use bald_binary_read::{read_u16_le, read_u32_le};
use bald_error::implementation::{integer_context as int_context, integer_context_message as int_context_message};
use bald_macho_types::UNWIND_SECOND_LEVEL_REGULAR;

/// One resolved compact-unwind record, addresses image-relative.
pub struct UnwindEntry {
    /// Function start, as an offset from the image base.
    pub func_off: u32,
    /// The arch encoding, already carrying the personality index and HAS_LSDA
    /// bit where applicable.
    pub encoding: u32,
    /// LSDA address (image-relative) if this frame has one.
    pub lsda_off: Option<u32>,
}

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

impl UnwindEntry {
    /// The zero-encoding row prevents a function's unwind rules extending
    /// into an uncovered gap.
    #[inline(always)]
    pub fn with_end(self, length: u32) -> Option<[Self; 2]> {
        let func_off = self.func_off.checked_add(length)?;
        Some([self, Self { func_off, encoding: 0, lsda_off: None }])
    }
}

/// Max regular-page entries: a page is 4 KiB; header 8 + 8 bytes/entry.
const PAGE_ENTRIES: usize = (0x1000 - 8) / 8;

/// Byte size of the `__unwind_info` section for the given counts. Must match
/// what `encode` produces so the section can be sized before layout.
pub fn section_size(entry_count: usize, lsda_count: usize, pers_count: usize) -> Result<usize> {
    Ok(UnwindLayout::new(entry_count, lsda_count, pers_count)?.total)
}

/// Encode the `__unwind_info` section. `entries` must be sorted by `func_off`.
/// `personalities` are image-relative offsets of the personality pointers
/// (GOT slots); the encodings reference them by 1-based index.
/// `end_off` is the image offset just past the last function (index sentinel).
pub fn encode(entries: &[UnwindEntry], personalities: &[u32], end_off: u32) -> Result<Vec<u8>> {
    if entries.windows(2).any(|pair| pair[0].func_off >= pair[1].func_off) {
        bail!("Mach-O compact-unwind entries are not strictly ordered");
    }
    if let Some(last) = entries.last()
        && end_off < last.func_off
    {
        bail!("Mach-O compact-unwind sentinel precedes the final function");
    }

    // LSDA index array: one (funcOff, lsdaOff) per entry that has an LSDA.
    let lsda_count = entries.iter().filter(|entry| entry.lsda_off.is_some()).count();
    let layout = UnwindLayout::new(entries.len(), lsda_count, personalities.len())?;
    if entries.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(layout.total);
    let w32 = |out: &mut Vec<u8>, v: u32| out.extend_from_slice(&v.to_le_bytes());
    // Both wire tables contain little-endian u32 pairs. Append each pair
    // together, with one capacity check rather than one per word.
    let pair = |out: &mut Vec<u8>, low: u32, high: u32| {
        out.extend_from_slice(&(u64::from(low) | (u64::from(high) << 32)).to_le_bytes());
    };

    w32(&mut out, 1); // version
    w32(&mut out, layout.common_off);
    w32(&mut out, 0); // regular pages need no common encodings
    w32(&mut out, layout.pers_off);
    w32(&mut out, layout.pers_count);
    w32(&mut out, layout.index_off);
    w32(&mut out, layout.index_count);

    for &p in personalities {
        w32(&mut out, p);
    }

    // Top-level index: one entry per page + a sentinel. Each page's LSDA slice
    // is contiguous because entries are function-ordered.
    let mut lsda_cursor = 0usize;
    let mut page_cursor = layout.pages_off;
    for page in entries.chunks(PAGE_ENTRIES) {
        let first_func = page[0].func_off;
        let lsda_here = layout
            .lsda_index_off_usize
            .checked_add(lsda_cursor.checked_mul(8).context("Mach-O compact-unwind LSDA cursor overflows usize")?)
            .context("Mach-O compact-unwind LSDA offset overflows usize")?;
        w32(&mut out, first_func);
        w32(&mut out, u32::try_from(page_cursor).map_err(|e| int_context(e, "Mach-O unwind page offset exceeds u32"))?);
        w32(&mut out, u32::try_from(lsda_here).map_err(|e| int_context(e, "Mach-O unwind LSDA offset exceeds u32"))?);
        lsda_cursor += page.iter().filter(|e| e.lsda_off.is_some()).count();
        page_cursor = page_cursor
            .checked_add(8)
            .and_then(|offset| page.len().checked_mul(8).and_then(|size| offset.checked_add(size)))
            .context("Mach-O compact-unwind page range overflows usize")?;
    }
    // Sentinel: past-the-end function offset, no page, end of LSDA array.
    w32(&mut out, end_off);
    w32(&mut out, 0);
    w32(&mut out, layout.pages_off_u32);

    // LSDA index array.
    for entry in entries {
        if let Some(lsda) = entry.lsda_off {
            pair(&mut out, entry.func_off, lsda);
        }
    }

    // Regular second-level pages.
    for page in entries.chunks(PAGE_ENTRIES) {
        w32(&mut out, UNWIND_SECOND_LEVEL_REGULAR);
        // entryPageOffset (u16) + entryCount (u16).
        out.extend_from_slice(&8u16.to_le_bytes());
        out.extend_from_slice(
            &u16::try_from(page.len())
                .map_err(|error| int_context(error, "Mach-O regular unwind page has too many entries"))?
                .to_le_bytes(),
        );
        for e in page.iter() {
            pair(&mut out, e.func_off, e.encoding);
        }
    }

    if out.len() != layout.total {
        bail!("Mach-O compact-unwind plan reserved {} bytes, but encoding produced {}", layout.total, out.len());
    }
    Ok(out)
}

/// The entries, personality array and end offset of an `__unwind_info`
/// section [`encode`] wrote: regular second-level pages, no common encodings.
pub fn decode(section: &[u8]) -> Option<(Vec<UnwindEntry>, Vec<u32>, u32)> {
    if read_u32_le(section, 0)? != 1 || read_u32_le(section, 8)? != 0 {
        return None;
    }
    let personality_at = read_u32_le(section, 12)? as usize;
    let personalities = (0..read_u32_le(section, 16)? as usize)
        .map(|index| read_u32_le(section, personality_at + index * 4))
        .collect::<Option<Vec<u32>>>()?;
    let index_at = read_u32_le(section, 20)? as usize;
    let index_count = read_u32_le(section, 24)? as usize;
    let sentinel = index_at + (index_count.checked_sub(1)?) * 12;
    let end_off = read_u32_le(section, sentinel)?;
    let (lsda_start, lsda_end) =
        (read_u32_le(section, index_at + 8)? as usize, read_u32_le(section, sentinel + 8)? as usize);
    // The LSDA array follows the entries' order.
    let lsdas = section.get(lsda_start..lsda_end)?.as_chunks::<8>().0;
    let mut lsdas = (lsdas.iter())
        .map(|lsda| {
            let (func, lsda) = lsda.split_at(4);
            (
                u32::from_le_bytes(func.try_into().unwrap_or_default()),
                u32::from_le_bytes(lsda.try_into().unwrap_or_default()),
            )
        })
        .peekable();
    let mut entries = Vec::with_capacity(section.len() / 8);
    for page in 0..index_count - 1 {
        let at = read_u32_le(section, index_at + page * 12 + 4)? as usize;
        if read_u32_le(section, at)? != UNWIND_SECOND_LEVEL_REGULAR {
            return None;
        }
        let first = at + usize::from(read_u16_le(section, at + 4)?);
        for entry in 0..usize::from(read_u16_le(section, at + 6)?) {
            let func_off = read_u32_le(section, first + entry * 8)?;
            let encoding = read_u32_le(section, first + entry * 8 + 4)?;
            while lsdas.next_if(|&(at, _)| at < func_off).is_some() {}
            let lsda_off = lsdas.next_if(|&(at, _)| at == func_off).map(|(_, lsda)| lsda);
            let lsda_off = lsda_off.filter(|_| encoding & bald_macho_types::UNWIND_HAS_LSDA != 0);
            entries.push(UnwindEntry { func_off, encoding, lsda_off });
        }
    }
    Some((entries, personalities, end_off))
}

struct UnwindLayout {
    common_off: u32,
    pers_off: u32,
    pers_count: u32,
    index_off: u32,
    index_count: u32,
    lsda_index_off_usize: usize,
    pages_off: usize,
    pages_off_u32: u32,
    total: usize,
}

enum LayoutError {
    Size(&'static str),
    Field(std::num::TryFromIntError, &'static str),
}
impl UnwindLayout {
    fn new(entry_count: usize, lsda_count: usize, pers_count: usize) -> Result<Self> {
        Self::checked(entry_count, lsda_count, pers_count, entry_count.div_ceil(PAGE_ENTRIES)).map_err(|e| match e {
            LayoutError::Size(message) => anyhow::Error::msg(message),
            LayoutError::Field(error, field) => int_context_message(error, format!("Mach-O {field} exceeds u32")),
        })
    }
    #[inline(always)]
    fn checked(entry_count: usize, lsda_count: usize, pers_count: usize, n_pages: usize) -> Result<Self, LayoutError> {
        if entry_count == 0 {
            return Ok(Self {
                common_off: 0,
                pers_off: 0,
                pers_count: 0,
                index_off: 0,
                index_count: 0,
                lsda_index_off_usize: 0,
                pages_off: 0,
                pages_off_u32: 0,
                total: 0,
            });
        }
        if lsda_count > entry_count {
            return Err(LayoutError::Size("Mach-O compact-unwind LSDA count exceeds entry count"));
        }
        let index_count =
            n_pages.checked_add(1).ok_or(LayoutError::Size("Mach-O compact-unwind index count overflows usize"))?;
        let common_off = 28usize;
        let pers_off = common_off;
        let index_off = pers_count
            .checked_mul(4)
            .and_then(|size| pers_off.checked_add(size))
            .ok_or(LayoutError::Size("Mach-O compact-unwind personality table overflows usize"))?;
        let lsda_index_off = index_count
            .checked_mul(12)
            .and_then(|size| index_off.checked_add(size))
            .ok_or(LayoutError::Size("Mach-O compact-unwind top-level index overflows usize"))?;
        let pages_off = lsda_count
            .checked_mul(8)
            .and_then(|size| lsda_index_off.checked_add(size))
            .ok_or(LayoutError::Size("Mach-O compact-unwind LSDA table overflows usize"))?;
        let total = n_pages
            .checked_mul(8)
            .and_then(|size| pages_off.checked_add(size))
            .and_then(|size| entry_count.checked_mul(8).and_then(|entries| size.checked_add(entries)))
            .ok_or(LayoutError::Size("Mach-O compact-unwind section size overflows usize"))?;
        let to_u32 =
            |value, field| u32::try_from(value).map_err(|conversion_error| LayoutError::Field(conversion_error, field));
        to_u32(total, "unwind section size")?;
        Ok(Self {
            common_off: to_u32(common_off, "unwind common-encoding offset")?,
            pers_off: to_u32(pers_off, "unwind personality offset")?,
            pers_count: to_u32(pers_count, "unwind personality count")?,
            index_off: to_u32(index_off, "unwind index offset")?,
            index_count: to_u32(index_count, "unwind index count")?,
            lsda_index_off_usize: lsda_index_off,
            pages_off,
            pages_off_u32: to_u32(pages_off, "unwind page offset")?,
            total,
        })
    }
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
    let raw: i64 = match enc & 0x0f {
        0x00 | 0x04 | 0x0c => bald_binary_read::read_i64_le(d, at)?,
        0x03 => i64::from(bald_binary_read::read_u32_le(d, at)?),
        0x0b => i64::from(bald_binary_read::read_i32_le(d, at)?),
        0x02 => i64::from(bald_binary_read::read_u16_le(d, at)?),
        0x0a => i64::from(bald_binary_read::read_i16_le(d, at)?),
        _ => return None,
    };
    match enc & 0x70 {
        // Absolute signed encodings retain their encoded two's-complement bit
        // pattern, matching the DWARF pointer representation.
        0x00 => Some(u64::from_ne_bytes(raw.to_ne_bytes())),
        0x10 => Some(sec_addr.wrapping_add(u64::try_from(at).ok()?).wrapping_add_signed(raw)),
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
/// the contribution's last record over it instead: trailing zeros there
/// are DW_CFA_nop. The last contribution's gap runs to the end of the
/// section, where a terminator is right.
pub fn pad_contribution_gaps(section: &mut [u8], starts: &[usize]) {
    for pair in starts.windows(2) {
        let (mut at, end) = (pair[0], pair[1].min(section.len()));
        let mut last = None;
        while let Some(length) = section.get(at..at + 4).map(|word| u32::from_le_bytes(word.try_into().unwrap())) {
            let next = at.saturating_add(4).saturating_add(length as usize);
            if length == 0 || length == u32::MAX || next > end {
                break;
            }
            last = Some((at, length));
            at = next;
        }
        if at < end && section[at..end].iter().all(|&byte| byte == 0) && !padding_cie(&mut section[at..end]) {
            let grown = last.and_then(|(record, length)| {
                Some((record, length.checked_add(u32::try_from(end - at).ok()?).filter(|&n| n != u32::MAX)?))
            });
            if let Some((record, length)) = grown {
                section[record..record + 4].copy_from_slice(&length.to_le_bytes());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encoded_size_matches_plan_across_regular_pages() {
        let entries: Vec<_> = (0..=PAGE_ENTRIES)
            .map(|index| UnwindEntry {
                func_off: u32::try_from(index * 4).unwrap(),
                encoding: 0x0100_0000,
                lsda_off: index.is_multiple_of(3).then(|| u32::try_from(0x8000 + index * 8).unwrap()),
            })
            .collect();
        let lsda_count = entries.iter().filter(|entry| entry.lsda_off.is_some()).count();
        let end_off = entries.last().unwrap().func_off + 4;
        let encoded = encode(&entries, &[0x4000], end_off).unwrap();
        assert_eq!(encoded.len(), section_size(entries.len(), lsda_count, 1).unwrap());
    }

    #[test]
    fn rejects_invalid_unwind_table_shape() {
        let duplicate = [
            UnwindEntry { func_off: 4, encoding: 0, lsda_off: None },
            UnwindEntry { func_off: 4, encoding: 0, lsda_off: None },
        ];
        assert!(encode(&duplicate, &[], 8).is_err());
        assert!(encode(&duplicate[..1], &[], 3).is_err());
        assert!(section_size(1, 2, 0).is_err());
        assert!(section_size(usize::MAX, 0, 0).is_err());
    }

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

#[cfg(kani)]
mod proofs;
