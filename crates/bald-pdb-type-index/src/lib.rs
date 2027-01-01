#![forbid(unsafe_code)]
//! Type-stream records indexed in parallel from the hash stream's block offsets (one per 8 KiB).

use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Records, u32_at};
use bald_failure::Failure;
use rayon::prelude::*;

/// `Records::from_stream`, indexed in parallel when `hashes` (the stream's
/// hash stream) has block offsets that agree with the records.
pub fn records(par: &bald_par::Par, bytes: Vec<u8>, hashes: &[u8]) -> Result<Records> {
    match offsets(par, &bytes, hashes) {
        Some(offsets) => {
            let mut bytes = bytes;
            bytes[..56].fill(0);
            Ok(Records { bytes, offsets })
        }
        None => Records::from_stream(bytes),
    }
}

/// Each record's offset in the stream, or none when the header or block
/// offsets don't describe the records exactly, or only one worker is available.
fn offsets(par: &bald_par::Par, bytes: &[u8], hashes: &[u8]) -> Option<Vec<u32>> {
    let field = |at| u32_at(bytes, at).ok();
    if field(4)? != 56 || field(8)? != FIRST || bytes.len() > u32::MAX as usize {
        return None;
    }
    let count = field(12)?.checked_sub(FIRST)? as usize;
    let payload = bytes.get(56..)?;
    if payload.len() != field(16)? as usize || count > payload.len() / 4 {
        return None;
    }
    // With one worker the serial walk avoids block setup and scheduling.
    if rayon::current_num_threads() == 1 {
        return None;
    }
    let (at, len) = (field(40)? as usize, field(44)? as usize);
    let pairs: Vec<(usize, usize)> = hashes
        .get(at..at.checked_add(len)?)?
        .as_chunks::<8>()
        .0
        .iter()
        .map(|pair| {
            let index = Le::get_at::<u32>(pair, 0);
            let offset = u32::from_le_bytes(pair[4..].try_into().unwrap());
            (index.wrapping_sub(FIRST) as usize, offset as usize)
        })
        .collect();
    // Blocks start at the first record and only move forward.
    if pairs.first() != Some(&(0, 0))
        || pairs.windows(2).any(|w| w[1].0 <= w[0].0 || w[1].1 <= w[0].1)
        || pairs.last()?.0 >= count.max(1)
        || pairs.last()?.1 >= payload.len().max(1)
    {
        return None;
    }
    let ends = pairs.iter().skip(1).copied().chain(std::iter::once((count, payload.len())));
    // Block record counts partition the final table. Lend each worker its
    // disjoint slice instead of allocating and concatenating per-block tables.
    let mut offsets = vec![0u32; count];
    let mut remaining = offsets.as_mut_slice();
    let blocks: Vec<_> = pairs
        .iter()
        .copied()
        .zip(ends)
        .map(|((first, start), (next, end))| {
            let (block, rest) = std::mem::take(&mut remaining).split_at_mut(next - first);
            remaining = rest;
            (start, end, block)
        })
        .collect();
    par.into_iter(blocks).try_for_each(|(start, end, offsets)| fill_block(payload, start, end, offsets)).ok()?;
    Some(offsets)
}

#[inline(always)]
fn fill_block(payload: &[u8], start: usize, end: usize, offsets: &mut [u32]) -> Result<(), Failure> {
    // Only the framing from record_iter is needed. The length includes
    // padding and the kind, but excludes its own two bytes.
    let mut block = payload.get(start..end).ok_or(Failure::Malformed)?;
    for slot in offsets {
        let len = usize::from(bald_binary_read::read_u16_le(block, 0).ok_or(Failure::Malformed)?) + 2;
        if len < 4 {
            return Err(Failure::Malformed);
        }
        *slot = u32::try_from(56 + end - block.len()).map_err(|_| Failure::DoesNotFit)?;
        block = block.get(len..).ok_or(Failure::Malformed)?;
    }
    block.is_empty().then_some(()).ok_or(Failure::Malformed)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_length_prefix_agrees_with_the_serial_reader() {
        // Start inside the payload and follow the variable record with a
        // minimal one to check both the stream offset and the block end.
        let start = 8;
        let mut payload = vec![0; start + 2 + usize::from(u16::MAX) + 4 + 1];
        for len in 0..=u16::MAX {
            let next = start + 2 + usize::from(len);
            let end = next + 4;
            Le::put_at(&mut payload, start, len);
            Le::put_at(&mut payload, next, 2u16);
            let valid = bald_codeview_types::record_iter(&payload[start..end]).all(|record| record.is_ok());
            let mut slots = [u32::MAX; 2];
            assert_eq!(fill_block(&payload, start, end, &mut slots).is_ok(), valid, "length {len}");
            if valid {
                assert_eq!(slots, [64, 56 + next as u32]);
            }
            assert!(fill_block(&payload, start, end - 1, &mut slots).is_err());
            assert!(fill_block(&payload, start, end + 1, &mut slots).is_err());
        }
    }

    fn record(i: u32) -> Vec<u8> {
        // LF_POINTER records of varied length, crossing many 8 KiB blocks.
        let len = 12 + 4 * (i % 9) as usize;
        let mut record = vec![0; len];
        Le::put_at(&mut record, 0, (len - 2) as u16);
        Le::put_at::<u16>(&mut record, 2, 0x1002u16);
        Le::put_at::<u32>(&mut record, 4, 0x74 + i % 7);
        record
    }

    #[test]
    fn parallel_offsets_match_a_serial_walk() {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let mut built = Records::default();
            for i in 0..20_000 {
                built.push(&record(i)).unwrap();
            }
            let (stream, hashes) = bald_codeview_type_stream::stream(par, built, 9).unwrap();
            let serial = Records::from_stream(stream.clone()).unwrap();
            let parallel = records(par, stream.clone(), &hashes).unwrap();
            assert_eq!(parallel.offsets, serial.offsets);
            assert_eq!(parallel.bytes, serial.bytes);
            assert!(offsets(par, &stream, &hashes).is_some());
            // Offsets that disagree with the records fall back to the walk.
            let mut wrong = hashes.clone();
            let at = u32_at(&stream, 40).unwrap() as usize + 12;
            wrong[at] ^= 4;
            assert!(offsets(par, &stream, &wrong).is_none());
            assert_eq!(records(par, stream, &wrong).unwrap().offsets, serial.offsets);
        });
    }
}
