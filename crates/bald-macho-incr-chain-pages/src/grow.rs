//! Grow one segment's start array without moving its import-record identities.

use bald_binary_read::{read_u16_le, read_u32_le};
use bald_macho_chain_encoding::table::put_segment;
use bald_macho_chain_encoding::{
    DYLD_CHAINED_PTR_64_OFFSET, DYLD_CHAINED_PTR_ARM64E_USERLAND, DYLD_CHAINED_PTR_START_MULTI,
    DYLD_CHAINED_PTR_START_NONE,
};

struct OverflowIndex(u16);
impl OverflowIndex {
    // The last 15-bit index (0x7fff) would encode as the empty page
    // sentinel when tagged, so the largest usable index is 0x7ffe.
    #[inline]
    fn shifted(index: u16, added: u16) -> Option<Self> {
        let index = index.checked_add(added)?;
        (index < DYLD_CHAINED_PTR_START_MULTI - 1).then_some(Self(index))
    }
    fn encode(self) -> u16 {
        self.0 | DYLD_CHAINED_PTR_START_MULTI
    }
}
#[inline(always)]
fn shifted_start(start: u16, added: u16) -> Option<u16> {
    match super::PageStart::decode(start) {
        super::PageStart::Empty | super::PageStart::Single(_) => Some(start),
        super::PageStart::Overflow(index) => Some(OverflowIndex::shifted(index, added)?.encode()),
    }
}

/// Write the starts of the pages that a record already has.
fn put_starts(record: &mut Vec<u8>, old: &[u8], array_end: usize, added: u16) -> Result<(), &'static str> {
    let mut at = 22;
    while at < array_end {
        let start = read_u16_le(old, at).ok_or("bad chained page start")?;
        let start = shifted_start(start, added).ok_or("chained overflow index cannot be encoded")?;
        record.extend_from_slice(&start.to_le_bytes());
        at += 2;
    }
    Ok(())
}

/// The record of a segment with fixups on more pages. `old` is its record
/// without the padding. The new pages have no fixups, and the overflow lists
/// move behind them.
fn grown(old: &[u8], old_pages: u16, pages: u16) -> Result<Vec<u8>, &'static str> {
    let added = pages - old_pages;
    let array_end = 22 + usize::from(old_pages) * 2;
    let head = old.get(4..20).ok_or("bad chained segment")?;
    let lists = old.get(array_end..).ok_or("bad chained overflow array")?;
    let size = u32::try_from(old.len() + usize::from(added) * 2).map_err(|_| "chained segment size exceeds u32")?;
    let mut record = Vec::with_capacity((size as usize).next_multiple_of(8));
    record.extend_from_slice(&size.to_le_bytes());
    record.extend_from_slice(head);
    record.extend_from_slice(&pages.to_le_bytes());
    put_starts(&mut record, old, array_end, added)?;
    record.resize(record.len() + usize::from(added) * 2, 0xff);
    record.extend_from_slice(lists);
    record.resize(record.len().next_multiple_of(8), 0);
    Ok(record)
}

/// Where each segment's record starts after the segment count, zero where no
/// page has fixups.
fn directory(blob: &[u8], starts: usize, count: usize) -> Option<Vec<u32>> {
    let mut infos = Vec::new();
    while infos.len() < count {
        infos.push(read_u32_le(blob, starts + 4 + infos.len() * 4)?);
    }
    Some(infos)
}

/// The first record behind `above` among the segments from `from` on.
fn first_after(infos: &[u32], from: usize, above: u32) -> Option<u32> {
    let mut first = None;
    let mut index = from;
    while index < infos.len() {
        let info = infos[index];
        if info > above && first.is_none_or(|first| info < first) {
            first = Some(info);
        }
        index += 1;
    }
    first
}

/// Write the directory with segment `root` at `place` and every record from
/// `end` on `delta` bytes later.
fn put_directory(
    out: &mut Vec<u8>,
    infos: &[u32],
    root: usize,
    place: usize,
    end: usize,
    delta: usize,
) -> Result<(), &'static str> {
    let mut index = 0;
    while index < infos.len() {
        let info = infos[index] as usize;
        let next = if index == root {
            place
        } else if info != 0 && info >= end {
            info.checked_add(delta).ok_or("chained segment index overflows")?
        } else {
            info
        };
        let next = u32::try_from(next).map_err(|_| "chained segment offset exceeds u32")?;
        out.extend_from_slice(&next.to_le_bytes());
        index += 1;
    }
    Ok(())
}

/// The bytes of `blob` with `record` for segment `root` in place of those
/// from `at` to `end`. What follows moves by whole records.
fn replaced(
    blob: &[u8],
    starts: usize,
    infos: &[u32],
    root: usize,
    at: usize,
    end: usize,
    record: &[u8],
) -> Result<Vec<u8>, &'static str> {
    let imports = read_u32_le(blob, 8).ok_or("bad chained imports")? as usize;
    let symbols = read_u32_le(blob, 12).ok_or("bad chained symbols")? as usize;
    let table = starts + 4;
    let head = blob.get(..8).ok_or("bad chained header")?;
    let fields = blob.get(16..table).ok_or("bad chained header")?;
    let gap = blob.get(table + infos.len() * 4..at).ok_or("bad chained segment")?;
    let rest = blob.get(end..).ok_or("bad chained segment")?;
    let delta = record.len().checked_sub(end - at).ok_or("chained segment unexpectedly shrank")?;
    let new_imports = u32::try_from(imports + delta).map_err(|_| "chained imports exceed u32")?;
    let new_symbols = u32::try_from(symbols + delta).map_err(|_| "chained symbols exceed u32")?;
    let mut out = Vec::with_capacity(blob.len() + delta);
    out.extend_from_slice(head);
    out.extend_from_slice(&new_imports.to_le_bytes());
    out.extend_from_slice(&new_symbols.to_le_bytes());
    out.extend_from_slice(fields);
    put_directory(&mut out, infos, root, at - starts, end - starts, delta)?;
    out.extend_from_slice(gap);
    out.extend_from_slice(record);
    out.extend_from_slice(rest);
    Ok(out)
}

/// The bytes of `blob` with room for `pages` pages in segment `root`, or
/// `None` if it has that already.
fn regrown(
    blob: &[u8],
    root: usize,
    pages: u16,
    offset: u64,
    page_size: u64,
    arm64e: bool,
) -> Result<Option<Vec<u8>>, &'static str> {
    let starts = read_u32_le(blob, 4).ok_or("bad chained starts")? as usize;
    let imports = read_u32_le(blob, 8).ok_or("bad chained imports")? as usize;
    let count = read_u32_le(blob, starts).ok_or("bad chained segment count")? as usize;
    if root >= count {
        return Err("chained segment index is outside its table");
    }
    let infos = directory(blob, starts, count).ok_or("bad chained segment index")?;
    let old = infos[root];
    if old == 0 {
        // Keep the records in segment order, as a full link writes them:
        // LLVM's reader rejects a record that starts before an earlier
        // segment's.
        let at = match first_after(&infos, root, 0) {
            Some(info) => starts + info as usize,
            None => imports,
        };
        let format = if arm64e { DYLD_CHAINED_PTR_ARM64E_USERLAND } else { DYLD_CHAINED_PTR_64_OFFSET };
        let mut record = Vec::new();
        let empty = vec![DYLD_CHAINED_PTR_START_NONE; usize::from(pages)];
        put_segment(&mut record, page_size as u16, format, offset, &empty);
        return Ok(Some(replaced(blob, starts, &infos, root, at, at, &record)?));
    }
    let at = starts + old as usize;
    let size = read_u32_le(blob, at).ok_or("bad chained segment size")? as usize;
    let old_pages = read_u16_le(blob, at + 20).ok_or("bad chained page count")?;
    if old_pages >= pages {
        return Ok(None);
    }
    let old_end = at + size;
    let end = match first_after(&infos, 0, old) {
        Some(info) => starts + info as usize,
        None => imports,
    };
    if old_end > end || end > imports || end - old_end >= 8 || !zeros(blob, old_end, end) {
        return Err("chained segment padding or arrays are not canonical");
    }
    let record = grown(blob.get(at..old_end).ok_or("bad chained segment")?, old_pages, pages)?;
    Ok(Some(replaced(blob, starts, &infos, root, at, end, &record)?))
}

/// Whether the bytes from `at` to `end` exist and are zero.
fn zeros(blob: &[u8], mut at: usize, end: usize) -> bool {
    while at < end && matches!(blob.get(at), Some(0)) {
        at += 1;
    }
    at >= end
}

pub(super) fn grow(
    blob: &mut Vec<u8>,
    root: usize,
    pages: u16,
    offset: u64,
    page_size: u64,
    arm64e: bool,
) -> Result<(), String> {
    if let Some(bytes) = regrown(blob, root, pages, offset, page_size, arm64e)? {
        *blob = bytes;
    }
    Ok(())
}

#[test]
fn growth_keeps_the_last_direct_and_overflow_starts_distinct() {
    assert_eq!(shifted_start(0x7fff, 9), Some(0x7fff));
    assert_eq!(shifted_start(0xfffd, 1), Some(0xfffe));
    assert_eq!(shifted_start(0xfffe, 1), None);
    assert_eq!(shifted_start(0xffff, 1), Some(0xffff));
}
