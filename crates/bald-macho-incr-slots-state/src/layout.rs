//! Layout of the flat Mach-O placement state.
use crate::{local_slots, selector_refs};

pub const MAGIC: &[u8; 8] = b"BMOINCSB";
/// The state ends in the hash of its 4 MiB chunk hashes.
pub const CHECKSUM: usize = 16;
pub const HEADER: usize = 8 + 16 + 24 + 16 * (TABLES + 1);
pub const SECTION: usize = 72;
pub const GLOBAL: usize = 40;
pub const IMPORT: usize = 64;
pub const LOCAL_GOT: usize = 16;
pub const OBJECT: usize = 64;
pub const ATOM: usize = 40;
pub const REF: usize = 4;
pub const DEF: usize = 4;
pub const IMPORT_REF: usize = 8;
pub const WEAK_COPY: usize = 4;
pub const TABLES: usize = 14;
const LOCAL_SYMBOL_SLOT: usize = local_slots::WIDTH;
pub const TABLE_WIDTHS: [usize; TABLES] = [
    SECTION,
    GLOBAL,
    IMPORT,
    LOCAL_GOT,
    OBJECT,
    ATOM,
    REF,
    DEF,
    IMPORT_REF,
    WEAK_COPY,
    4,
    LOCAL_SYMBOL_SLOT,
    8,
    selector_refs::WIDTH,
];

pub fn fixed16(text: &str) -> [u8; 16] {
    let mut field = [0u8; 16];
    let bytes = &text.as_bytes()[..text.len().min(16)];
    field[..bytes.len()].copy_from_slice(bytes);
    field
}

pub fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap_or_default())
}

pub fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap_or_default())
}

pub fn table(bytes: &[u8], index: usize, width: usize) -> Option<(usize, usize)> {
    let at = usize::try_from(u64_at(bytes, 48 + index * 16)).ok()?;
    let count = usize::try_from(u64_at(bytes, 56 + index * 16)).ok()?;
    (at.checked_add(count.checked_mul(width)?)? <= bytes.len()).then_some((at, count))
}

/// Check the version and separate the body from its checksum.
pub fn split(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    (bytes.len() >= HEADER + CHECKSUM && &bytes[..8] == MAGIC).then(|| bytes.split_at(bytes.len() - CHECKSUM))
}

/// Locate object records and names without reading any table contents.
pub fn object_tables(bytes: &[u8]) -> Option<((usize, usize), (usize, usize))> {
    let (bytes, _) = split(bytes)?;
    Some((table(bytes, 4, OBJECT)?, table(bytes, TABLES, 1)?))
}

/// Object names span just 1.2 MB at the end of rust-analyzer's 89 MB names table.
pub fn object_names_span(bytes: &[u8]) -> Option<(usize, usize)> {
    let ((objects, count), (names, len)) = object_tables(bytes)?;
    let records = &bytes[objects..objects + count * OBJECT];
    let (mut low, mut high) = (usize::MAX, 0);
    for record in records.as_chunks::<OBJECT>().0 {
        let start = u32_at(record, 0) as usize;
        low = low.min(start);
        high = high.max(start.checked_add(u32_at(record, 4) as usize)?);
    }
    (low < high && high <= len).then(|| (names + low, high - low))
}

pub fn object_names(bytes: &[u8]) -> Option<Vec<&str>> {
    let ((objects, count), (names, len)) = object_tables(bytes)?;
    let names = &bytes[names..names + len];
    let records = &bytes[objects..objects + count * OBJECT];
    (records.as_chunks::<OBJECT>().0.iter())
        .map(|record| {
            let (offset, len) = (u32_at(record, 0) as usize, u32_at(record, 4) as usize);
            std::str::from_utf8(names.get(offset..offset.checked_add(len)?)?).ok()
        })
        .collect()
}

/// Search a sorted table of names without decoding unrelated rows.
pub fn find(mut high: usize, cmp: impl Fn(usize) -> std::cmp::Ordering) -> Option<usize> {
    let mut low = 0;
    while low < high {
        let middle = (low + high) / 2;
        match cmp(middle) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Some(middle),
        }
    }
    None
}

/// Table slices and name pool in the order the encoder writes them.
pub type Tables<'a> = [(&'a [u8], usize); TABLES];
pub fn tables(bytes: &[u8]) -> Option<(Tables<'_>, &str)> {
    bytes.get(..HEADER)?;
    let mut tables = [(&bytes[..0], 0); TABLES];
    // The encoder puts tables back to back. An overlapping table
    // could turn a placement edit into a change to an unrelated row.
    let mut next = HEADER;
    for (index, width) in TABLE_WIDTHS.into_iter().enumerate() {
        let (at, count) = table(bytes, index, width)?;
        (at == next).then_some(())?;
        next = at + count * width;
        tables[index] = (&bytes[at..next], count);
    }
    let (at, len) = table(bytes, TABLES, 1)?;
    let names = std::str::from_utf8(&bytes[at..at + len]).ok()?;
    (at == next && at + len == bytes.len()).then_some((tables, names))
}
