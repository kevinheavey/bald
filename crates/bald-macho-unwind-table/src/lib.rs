//! The table in `__TEXT,__unwind_info`, which `libunwind` reads to unwind
//! frames (backtraces and C++ exception propagation), from resolved
//! compact-unwind entries.
//!
//! [`encode`] writes "regular" second-level pages (full `(functionOffset,
//! encoding)` pairs), which [`decode`] reads back so that a patch can merge
//! entries into them. [`encode_compressed`] writes what ld64 and lld do.
//! Neighbouring entries with one encoding fold into the first; the commonest
//! encodings go in a table of at most 127 that every page indexes, and each
//! page keeps its own table for the rest. An entry is then four bytes, and a
//! page that would hold fewer entries this way is still written regular, so a
//! table of mostly unique (DWARF) encodings stays as large as a regular one.

mod plan;
mod write;

use anyhow::{Error, Result};
use bald_binary_read::{read_u16_le, read_u32_le};
use bald_macho_types::{UNWIND_MODE_MASK, UNWIND_SECOND_LEVEL_REGULAR};
use plan::{ENCODINGS, OFFSET_MASK};
use write::{Layout, TOO_LARGE};

/// One resolved compact-unwind record, addresses image-relative.
#[derive(Clone, Copy)]
pub struct UnwindEntry {
    /// Function start, as an offset from the image base.
    pub func_off: u32,
    /// The arch encoding, already carrying the personality index and HAS_LSDA
    /// bit where applicable.
    pub encoding: u32,
    /// LSDA address (image-relative) if this frame has one.
    pub lsda_off: Option<u32>,
}

/// `UNWIND_X86_64_MODE_STACK_IND` (and i386's): the unwinder reads the
/// stack size from the function's `sub` at the entry's address, so two
/// functions cannot share an entry.
const X86_MODE_STACK_IND: u32 = 0x0300_0000;

/// Whether `next` can fold into the entry `first` starts, the one before
/// it: one encoding (which carries the personality) and no LSDA, whose
/// offsets the personality reads from the function's start.
pub fn folds(first: &UnwindEntry, next: &UnwindEntry, x86: bool) -> bool {
    first.encoding == next.encoding
        && first.lsda_off.is_none()
        && next.lsda_off.is_none()
        && foldable(next.encoding, x86)
}

/// Whether an entry with `encoding` and no LSDA can fold at all.
pub fn foldable(encoding: u32, x86: bool) -> bool {
    !(x86 && encoding & UNWIND_MODE_MASK == X86_MODE_STACK_IND)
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
const COMMON_ENCODINGS: usize = 127;

/// Byte size of what [`encode`] writes for the given counts, so the section
/// can be sized before layout.
pub fn section_size(entry_count: usize, lsda_count: usize, pers_count: usize) -> Result<usize> {
    regular_size(entry_count, lsda_count, pers_count).map(|size| size as usize).map_err(Error::msg)
}

fn regular_size(entries: usize, lsdas: usize, personalities: usize) -> Result<u32, &'static str> {
    if entries == 0 {
        return Ok(0);
    }
    if lsdas > entries {
        return Err("Mach-O compact-unwind LSDA count exceeds entry count");
    }
    let (Ok(entries), Ok(lsdas), Ok(personalities)) =
        (u32::try_from(entries), u32::try_from(lsdas), u32::try_from(personalities))
    else {
        return Err(TOO_LARGE);
    };
    let pages = entries.div_ceil(PAGE_ENTRIES as u32);
    let total = Layout::new(0, personalities, pages, lsdas).pages + 8 * u64::from(pages) + 8 * u64::from(entries);
    u32::try_from(total).map_err(|_| TOO_LARGE)
}

/// Encode the `__unwind_info` section in regular pages. `entries` must be
/// sorted by `func_off`. `personalities` are image-relative offsets of the
/// personality pointers (GOT slots); the encodings reference them by 1-based
/// index. `end_off` is the image offset just past the last function (index
/// sentinel).
pub fn encode(entries: &[UnwindEntry], personalities: &[u32], end_off: u32) -> Result<Vec<u8>> {
    regular(entries, personalities, end_off).map_err(Error::msg)
}

/// As [`encode`], but folded and in compressed pages where those hold more.
pub fn encode_compressed(entries: &[UnwindEntry], personalities: &[u32], end_off: u32, x86: bool) -> Result<Vec<u8>> {
    compressed(entries, personalities, end_off, x86).map_err(Error::msg)
}

fn regular(entries: &[UnwindEntry], personalities: &[u32], end_off: u32) -> Result<Vec<u8>, &'static str> {
    check_order(entries, end_off)?;
    if entries.is_empty() {
        return Ok(Vec::new());
    }
    write::write(entries, &[], &plan::regular_pages(entries.len()), personalities, end_off)
}

fn compressed(
    entries: &[UnwindEntry],
    personalities: &[u32],
    end_off: u32,
    x86: bool,
) -> Result<Vec<u8>, &'static str> {
    check_order(entries, end_off)?;
    if entries.is_empty() {
        return Ok(Vec::new());
    }
    let folded = plan::fold(entries, x86);
    if plan::mostly_dwarf(&folded, x86) {
        return write::write(&folded, &[], &plan::regular_pages(folded.len()), personalities, end_off);
    }
    let common = plan::common_encodings(&folded);
    let pages = plan::pages(&folded, &common);
    // Regular pages index no common encoding: without a compressed page,
    // the table is dead weight.
    let common = if plan::all_regular(&pages) { Vec::new() } else { common };
    write::write(&folded, &common, &pages, personalities, end_off)
}

/// The offsets must increase, and none may pass the end.
fn check_order(entries: &[UnwindEntry], end_off: u32) -> Result<(), &'static str> {
    let mut next = 0u64;
    for entry in entries {
        if u64::from(entry.func_off) < next {
            return Err("Mach-O compact-unwind entries are not strictly ordered");
        }
        next = u64::from(entry.func_off) + 1;
    }
    if next > u64::from(end_off) + 1 {
        return Err("Mach-O compact-unwind sentinel precedes the final function");
    }
    Ok(())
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
        let count = usize::from(read_u16_le(section, at + 6)?);
        let rows = section.get(first..first.checked_add(count * 8)?)?.as_chunks::<8>().0;
        let row = |bytes: &[u8; 8]| {
            let pair = u64::from_le_bytes(*bytes);
            UnwindEntry { func_off: pair as u32, encoding: (pair >> 32) as u32, lsda_off: None }
        };
        if lsdas.peek().is_none() {
            entries.extend(rows.iter().map(row));
            continue;
        }
        for UnwindEntry { func_off, encoding, .. } in rows.iter().map(row) {
            while lsdas.next_if(|&(at, _)| at < func_off).is_some() {}
            let lsda_off = lsdas.next_if(|&(at, _)| at == func_off).map(|(_, lsda)| lsda);
            let lsda_off = lsda_off.filter(|_| encoding & bald_macho_types::UNWIND_HAS_LSDA != 0);
            entries.push(UnwindEntry { func_off, encoding, lsda_off });
        }
    }
    Some((entries, personalities, end_off))
}

/// What [`size_bound`] needs, each an upper bound over the entries
/// [`encode_compressed`] will be given.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Entries once folded: maximal runs of foldable equal encodings.
    pub runs: usize,
    /// Distinct encodings.
    pub encodings: usize,
    pub lsdas: usize,
    pub personalities: usize,
    /// From the first function to the last entry, in bytes.
    pub span: u64,
}

/// An upper bound on [`encode_compressed`]'s output size.
///
/// Every page but the last holds at least a regular page's 511 entries
/// (a compressed page that holds fewer is written regular), so there are
/// at most `runs / 511` pages, rounded up, and a page takes at most 12
/// bytes and 8 per entry. With fewer than 256 encodings no page runs out
/// of indexes, each needs at most `encodings - 127` (or none) of its own,
/// and only a page whose next entry lies 24 bits past its first function
/// closes early and becomes regular: each such page spans 16 MiB.
pub fn size_bound(counts: Counts) -> usize {
    let Counts { runs, encodings, lsdas, personalities, span } = counts;
    if runs == 0 {
        return 0;
    }
    let pages = runs.div_ceil(PAGE_ENTRIES);
    let common = encodings.min(COMMON_ENCODINGS);
    let fixed = 28 + 4 * common + 4 * personalities + 12 * (pages + 1) + 8 * lsdas;
    let general = 12 * pages + 8 * runs;
    let body = if encodings < ENCODINGS {
        let locals = encodings - common;
        let regular = usize::try_from(span / u64::from(OFFSET_MASK)).map_or(pages, |early| early.min(pages));
        let compressed = 0x1000 * regular + 12 * pages + 4 * runs + 4 * pages * locals;
        compressed.min(general)
    } else {
        general
    };
    fixed + body
}
