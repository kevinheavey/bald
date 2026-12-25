//! Reading the blob back.

/// One section's record: where its tables are in the blob, each from its
/// start to its end.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Record {
    pub section: usize,
    pub offsets: (usize, usize),
    pub long: (usize, usize),
    pub order: (usize, usize),
    pub frags: (usize, usize),
}

/// The record at `off` of a blob whose offset tables have `offsets_len`
/// bytes, and where the next one starts.
#[inline]
pub fn record_at(blob: &[u8], off: usize, offsets_len: usize) -> Option<(Record, usize)> {
    let rd = |at: usize| Some(u32::from_le_bytes(*blob.get(at..)?.first_chunk()?) as usize);
    let (section, nfrags, nlong) = (rd(off)?, rd(off + 4)?, rd(off + 8)?);
    let offsets = (off + 12, off + 12 + offsets_len);
    // `MergeScanSec` has the rows' sizes.
    let long = (offsets.1, offsets.1.checked_add(nlong.checked_mul(8)?)?);
    let order = (long.1, long.1.checked_add(nfrags.checked_mul(2)?)?);
    let frags = (order.1, order.1.checked_add(nfrags.checked_mul(20)?)?);
    let end = frags.1.checked_next_multiple_of(4)?;
    (end <= blob.len()).then_some((Record { section, offsets, long, order, frags }, end))
}

/// The section and offset of each record before the first that does not fit,
/// in order of the section, then of the offset.
pub fn starts(blob: &[u8], offsets_len: usize) -> Vec<(usize, usize)> {
    let mut starts = Vec::new();
    let mut off = 8;
    let count = blob.first_chunk().map_or(0, |count| u32::from_le_bytes(*count));
    for _ in 0..count {
        let Some((record, end)) = record_at(blob, off, offsets_len) else { break };
        starts.push((record.section, off));
        off = end;
    }
    starts.sort_unstable();
    starts
}
