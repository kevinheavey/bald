//! The bytes of the table, for any division of its entries into pages.

use crate::{COMMON_ENCODINGS, UnwindEntry};
use bald_macho_types::{UNWIND_SECOND_LEVEL_COMPRESSED, UNWIND_SECOND_LEVEL_REGULAR};

/// A second-level page, which holds the entries after the last page's.
pub(crate) enum Page {
    /// Each entry's offset and encoding, in 8 bytes.
    Regular { count: usize },
    /// Each entry's offset from the page's first function, in 24 bits, below
    /// the 8-bit index of its encoding: in the common ones, then in `locals`.
    Compressed { locals: Vec<u32>, indexes: Vec<u8> },
}

impl Page {
    pub(crate) fn count(&self) -> usize {
        match self {
            Page::Regular { count } => *count,
            Page::Compressed { indexes, .. } => indexes.len(),
        }
    }

    fn size(&self) -> u64 {
        match self {
            Page::Regular { count } => 8 + 8 * *count as u64,
            Page::Compressed { locals, indexes } => 12 + 4 * indexes.len() as u64 + 4 * locals.len() as u64,
        }
    }
}

fn w16(out: &mut Vec<u8>, value: u16) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn w32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

/// Two words at once, with one capacity check.
fn pair(out: &mut Vec<u8>, low: u32, high: u32) {
    out.extend_from_slice(&(u64::from(low) | (u64::from(high) << 32)).to_le_bytes());
}

fn words(out: &mut Vec<u8>, values: &[u32]) {
    for &value in values {
        w32(out, value);
    }
}

pub(crate) fn lsda_count(entries: &[UnwindEntry]) -> usize {
    let mut count = 0;
    for entry in entries {
        if entry.lsda_off.is_some() {
            count += 1;
        }
    }
    count
}

/// Where the parts that follow the header and the common encodings start.
pub(crate) struct Layout {
    personalities: u64,
    index: u64,
    lsdas: u64,
    pub(crate) pages: u64,
}

impl Layout {
    pub(crate) fn new(common: u32, personalities: u32, pages: u32, lsdas: u32) -> Self {
        let personalities_at = 28 + 4 * u64::from(common);
        let index = personalities_at + 4 * u64::from(personalities);
        let lsdas_at = index + 12 * (u64::from(pages) + 1);
        Self { personalities: personalities_at, index, lsdas: lsdas_at, pages: lsdas_at + 8 * u64::from(lsdas) }
    }
}

pub(crate) const TOO_LARGE: &str = "Mach-O unwind section size exceeds u32";

/// The section's bytes, if their number fits 32 bits: every offset in them
/// then does too.
pub(crate) fn write(
    entries: &[UnwindEntry],
    common: &[u32],
    pages: &[Page],
    personalities: &[u32],
    end_off: u32,
) -> Result<Vec<u8>, &'static str> {
    let (Ok(personality_count), Ok(page_count), Ok(lsdas)) =
        (u32::try_from(personalities.len()), u32::try_from(pages.len()), u32::try_from(lsda_count(entries)))
    else {
        return Err(TOO_LARGE);
    };
    debug_assert!(common.len() <= COMMON_ENCODINGS);
    let common_count = common.len() as u32;
    let layout = Layout::new(common_count, personality_count, page_count, lsdas);
    let mut total = layout.pages;
    for page in pages {
        total += page.size();
    }
    let Ok(total) = u32::try_from(total) else {
        return Err(TOO_LARGE);
    };

    let mut out = Vec::with_capacity(total as usize);
    w32(&mut out, 1); // version
    w32(&mut out, 28);
    w32(&mut out, common_count);
    w32(&mut out, layout.personalities as u32);
    w32(&mut out, personality_count);
    w32(&mut out, layout.index as u32);
    w32(&mut out, page_count + 1);
    words(&mut out, common);
    words(&mut out, personalities);
    index(&mut out, entries, pages, layout.pages as u32, layout.lsdas as u32, end_off);
    lsda_list(&mut out, entries);
    page_bodies(&mut out, entries, pages);
    Ok(out)
}

/// One row for each page, then one that ends the last page.
fn index(out: &mut Vec<u8>, entries: &[UnwindEntry], pages: &[Page], pages_at: u32, lsdas_at: u32, end_off: u32) {
    let (mut rest, mut page_at, mut lsda_at) = (entries, pages_at, lsdas_at);
    for page in pages {
        let (here, after) = rest.split_at(page.count());
        w32(out, here[0].func_off);
        w32(out, page_at);
        w32(out, lsda_at);
        page_at += page.size() as u32;
        lsda_at += 8 * lsda_count(here) as u32;
        rest = after;
    }
    w32(out, end_off);
    w32(out, 0);
    w32(out, lsda_at);
}

/// The function and the LSDA of each entry that has one.
fn lsda_list(out: &mut Vec<u8>, entries: &[UnwindEntry]) {
    for entry in entries {
        if let Some(lsda) = entry.lsda_off {
            pair(out, entry.func_off, lsda);
        }
    }
}

fn page_bodies(out: &mut Vec<u8>, entries: &[UnwindEntry], pages: &[Page]) {
    let mut rest = entries;
    for page in pages {
        let (here, after) = rest.split_at(page.count());
        match page {
            Page::Regular { count } => {
                w32(out, UNWIND_SECOND_LEVEL_REGULAR);
                w16(out, 8);
                w16(out, *count as u16);
                regular_rows(out, here);
            }
            Page::Compressed { locals, indexes } => {
                w32(out, UNWIND_SECOND_LEVEL_COMPRESSED);
                w16(out, 12);
                w16(out, indexes.len() as u16);
                w16(out, 12 + 4 * indexes.len() as u16);
                w16(out, locals.len() as u16);
                compressed_rows(out, here, indexes);
                words(out, locals);
            }
        }
        rest = after;
    }
}

fn regular_rows(out: &mut Vec<u8>, entries: &[UnwindEntry]) {
    for entry in entries {
        pair(out, entry.func_off, entry.encoding);
    }
}

fn compressed_rows(out: &mut Vec<u8>, entries: &[UnwindEntry], indexes: &[u8]) {
    let first = entries[0].func_off;
    for (entry, &index) in entries.iter().zip(indexes) {
        w32(out, (u32::from(index) << 24) | (entry.func_off - first));
    }
}
