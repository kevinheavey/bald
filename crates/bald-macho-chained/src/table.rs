//! The table that says where each page's chain starts and what they bind to.

use bald_macho_chain_encoding::SegmentSpan;
use bald_macho_chain_encoding::imports::{ImportFormat, ImportRow, put_import};

/// `dyld_chained_fixups_header`, up to a multiple of eight bytes. `starts`
/// begins with a u64 field in each segment, so everything before the
/// imports is aligned.
const HEADER: u32 = 32;

/// One `dyld_chained_starts_in_segment`, up to a multiple of eight bytes as
/// the next one's u64 `segment_offset` must stay aligned.
pub fn put_segment(out: &mut Vec<u8>, page_size: u16, pointer_format: u16, offset: u64, starts: &[u16]) {
    let size = 22 + 2 * starts.len();
    out.extend_from_slice(&(size as u32).to_le_bytes());
    out.extend_from_slice(&page_size.to_le_bytes());
    out.extend_from_slice(&pointer_format.to_le_bytes());
    out.extend_from_slice(&offset.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // max_valid_pointer
    out.extend_from_slice(&(starts.len() as u16).to_le_bytes());
    for start in starts {
        out.extend_from_slice(&start.to_le_bytes());
    }
    out.resize(out.len().next_multiple_of(8), 0);
}

/// `dyld_chained_starts_in_image`: the position of each segment's record,
/// zero where no page has fixups, and then the records.
fn put_segments(out: &mut Vec<u8>, page_size: u16, pointer_format: u16, segments: &[SegmentSpan], pages: &[Vec<u16>]) {
    let mut records: Vec<u8> = Vec::new();
    let table = (4 + 4 * segments.len()).next_multiple_of(8);
    out.extend_from_slice(&(segments.len() as u32).to_le_bytes());
    for (segment, starts) in segments.iter().zip(pages) {
        let at = if starts.is_empty() { 0 } else { (table + records.len()) as u32 };
        out.extend_from_slice(&at.to_le_bytes());
        if !starts.is_empty() {
            put_segment(&mut records, page_size, pointer_format, segment.offset.0, starts);
        }
    }
    out.resize(HEADER as usize + table, 0);
    out.extend_from_slice(&records);
}

/// The whole table. `None` if a position in it does not fit 32 bits.
pub fn write_table(
    page_size: u16,
    pointer_format: u16,
    segments: &[SegmentSpan],
    pages: &[Vec<u16>],
    rows: &[ImportRow],
    names: &[u8],
) -> Option<Vec<u8>> {
    let format = ImportFormat::Plain.widen(rows);
    let mut out = vec![0; HEADER as usize];
    put_segments(&mut out, page_size, pointer_format, segments, pages);
    let imports = out.len();
    for &row in rows {
        put_import(&mut out, format, row);
    }
    let symbols = out.len();
    if symbols > u32::MAX as usize {
        return None;
    }
    // Fixups version 0 and uncompressed names.
    out[4..8].copy_from_slice(&HEADER.to_le_bytes());
    out[8..12].copy_from_slice(&(imports as u32).to_le_bytes());
    out[12..16].copy_from_slice(&(symbols as u32).to_le_bytes());
    out[16..20].copy_from_slice(&(rows.len() as u32).to_le_bytes());
    out[20..24].copy_from_slice(&format.raw().to_le_bytes());
    out.extend_from_slice(names);
    out.resize(out.len().next_multiple_of(8), 0);
    Some(out)
}
