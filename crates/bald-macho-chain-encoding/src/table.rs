//! The table that says where each page's chain starts and what they bind to.

use crate::SegmentSpan;
use crate::imports::{ImportFormat, ImportRow, put_import};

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
fn segments_table(page_size: u16, pointer_format: u16, segments: &[SegmentSpan], pages: &[Vec<u16>]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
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
    out.resize(table, 0);
    out.extend_from_slice(&records);
    out
}

fn put_fields(out: &mut Vec<u8>, fields: &[u32]) {
    for field in fields {
        out.extend_from_slice(&field.to_le_bytes());
    }
}

fn put_imports(out: &mut Vec<u8>, format: ImportFormat, rows: &[ImportRow]) {
    for &row in rows {
        put_import(out, format, row);
    }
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
    let starts = segments_table(page_size, pointer_format, segments, pages);
    let imports = HEADER as usize + starts.len();
    let symbols = imports + format.width() * rows.len();
    if symbols > u32::MAX as usize {
        return None;
    }
    let mut out = Vec::with_capacity((symbols + names.len()).next_multiple_of(8));
    // Fixups version 0 and uncompressed names.
    put_fields(&mut out, &[0, HEADER, imports as u32, symbols as u32, rows.len() as u32, format.raw(), 0, 0]);
    out.extend_from_slice(&starts);
    put_imports(&mut out, format, rows);
    out.extend_from_slice(names);
    out.resize(out.len().next_multiple_of(8), 0);
    Some(out)
}

/// `table` with other import records, in `format`, and `names` after its
/// strings. The records are at `imports` and the strings at `symbols`.
/// `None` if a position does not fit 32 bits.
pub fn replace_imports(
    table: &[u8],
    imports: usize,
    symbols: usize,
    format: ImportFormat,
    rows: &[ImportRow],
    names: &[u8],
) -> Option<Vec<u8>> {
    let new_symbols = imports + format.width() * rows.len();
    if new_symbols > u32::MAX as usize {
        return None;
    }
    let size = new_symbols + (table.len() - symbols) + names.len();
    let mut out = Vec::with_capacity(size.next_multiple_of(8));
    out.extend_from_slice(&table[..12]);
    put_fields(&mut out, &[new_symbols as u32, rows.len() as u32, format.raw()]);
    out.extend_from_slice(&table[24..imports]);
    put_imports(&mut out, format, rows);
    out.extend_from_slice(&table[symbols..]);
    out.extend_from_slice(names);
    out.resize(out.len().next_multiple_of(8), 0);
    Some(out)
}
