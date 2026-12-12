//! Type-stream records indexed in parallel from the hash stream's block offsets (one per 8 KiB).

use anyhow::Result;
use bald_binary_read::endian::{ByteOrder, Le};
use bald_codeview_types::{FIRST, Records, record_iter, u32_at};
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

// Share the entire partition, fill and publication path with the bounded scheduler.
include!("offsets.rs");

#[inline(always)]
fn fill_lengths(
    start: usize,
    end: usize,
    offsets: &mut [std::mem::MaybeUninit<u32>],
    records: impl Iterator<Item = Option<usize>>,
) -> Option<()> {
    let mut at = start;
    let mut written = 0;
    for record in records {
        offsets.get_mut(written)?.write(u32::try_from(56 + at).ok()?);
        at += record?;
        written += 1;
    }
    (written == offsets.len() && at == end).then_some(())
}

#[cfg(test)]
mod tests {
    use super::*;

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
            let (stream, hashes) = bald_codeview_types::stream(par, built, 9).unwrap();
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

#[cfg(kani)]
mod proofs;
