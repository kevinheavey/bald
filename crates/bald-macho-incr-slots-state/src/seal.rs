//! Seal the flat placement state by hashing its 4 MiB chunks in order.
//! In-place field updates may straddle one or more chunk boundaries.
use crate::layout::CHECKSUM;
use rayon::prelude::*;

pub const CHUNK: usize = 4 << 20;
pub type Hash = [u8; CHECKSUM];
pub type Fields = Vec<(usize, Vec<u8>)>;

pub fn hash(bytes: &[u8]) -> Hash {
    twox_hash::XxHash3_128::oneshot(bytes).to_le_bytes()
}

pub fn chunks(par: &bald_par::Par, bytes: &[u8]) -> Vec<Hash> {
    par.chunks(bytes, CHUNK).map(hash).collect()
}

pub fn checksum(par: &bald_par::Par, bytes: &[u8]) -> Hash {
    hash(chunks(par, bytes).as_flattened())
}

/// Append the checksum of the updated state without materializing it.
pub fn seal(par: &bald_par::Par, bytes: &[u8], fields: Fields) -> Option<Fields> {
    seal_with(par, bytes, fields, &[])
}

/// Seal field edits using the chunk hashes returned by [chunks] for these
/// exact bytes. Pass an empty slice to hash every chunk.
pub fn seal_with(par: &bald_par::Par, bytes: &[u8], mut fields: Fields, old: &[Hash]) -> Option<Fields> {
    (old.is_empty() || old.len() == bytes.len().div_ceil(CHUNK)).then_some(())?;
    fields.sort_unstable_by_key(|&(at, _)| at);
    let mut end = 0;
    for (at, field) in &fields {
        (*at >= end).then_some(())?;
        end = at.checked_add(field.len())?;
        (end <= bytes.len()).then_some(())?;
    }
    // A crate's codegen units often occupy one contiguous name range.
    fields.dedup_by(|(start, field), (at, previous)| {
        if *at + previous.len() != *start {
            return false;
        }
        previous.extend_from_slice(field);
        true
    });
    let sums: Vec<_> = par
        .chunks(bytes, CHUNK)
        .enumerate()
        .map(|(index, bytes)| with_fields(index * CHUNK, bytes, &fields, old.get(index)))
        .collect();
    fields.push((bytes.len(), hash(sums.as_flattened()).to_vec()));
    Some(fields)
}

fn with_fields(start: usize, bytes: &[u8], fields: &[(usize, Vec<u8>)], old: Option<&Hash>) -> Hash {
    let end = start + bytes.len();
    let first = fields.partition_point(|(at, field)| at + field.len() <= start);
    if fields.get(first).is_none_or(|(at, _)| *at >= end) {
        return old.copied().unwrap_or_else(|| hash(bytes));
    }
    let mut part = twox_hash::XxHash3_128::default();
    let mut cursor = start;
    for (at, field) in &fields[first..] {
        if *at >= end {
            break;
        }
        let from = start.max(*at);
        let to = end.min(at + field.len());
        part.write(&bytes[cursor - start..from - start]);
        part.write(&field[from - at..to - at]);
        cursor = to;
    }
    part.write(&bytes[cursor - start..]);
    part.finish_128().to_le_bytes()
}

/// Materialize the sealed state when a caller needs the whole buffer.
pub fn apply(bytes: &[u8], fields: Fields) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(bytes.len() + CHECKSUM);
    out.extend_from_slice(bytes);
    out.extend_from_slice(&[0; CHECKSUM]);
    for (at, field) in fields {
        out.get_mut(at..at.checked_add(field.len())?)?.copy_from_slice(&field);
    }
    Some(out)
}
