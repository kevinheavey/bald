//! The offsets that thread-local descriptors state. Each is three words: a
//! function, a key and the variable's place in the initial data.

use crate::{Failure, field};

/// Turn the last word of each descriptor in `records` from an address into an
/// offset from `first`, if it is in the initial data. That ends at `last`, where a
/// variable without a size may start. Returns whether the last record is whole.
pub fn offsets<const WIDE: bool>(records: &mut [u8], first: u64, last: u64) -> bool {
    let pointer = if WIDE { 8 } else { 4 };
    let mut at = 2 * pointer;
    while at < records.len() {
        let done = if WIDE { offset64(records, at, first, last) } else { offset32(records, at, first, last) };
        if done.is_err() {
            return false;
        }
        at += 3 * pointer;
    }
    at == records.len() + 2 * pointer
}

fn offset64(records: &mut [u8], at: usize, first: u64, last: u64) -> Result<(), Failure<()>> {
    let word = field::<8, _>(records, at)?;
    let value = u64::from_le_bytes(*word);
    if first <= value && value <= last {
        *word = (value - first).to_le_bytes();
    }
    Ok(())
}

fn offset32(records: &mut [u8], at: usize, first: u64, last: u64) -> Result<(), Failure<()>> {
    let word = field::<4, _>(records, at)?;
    let value = u64::from(u32::from_le_bytes(*word));
    if first <= value && value <= last {
        *word = ((value - first) as u32).to_le_bytes();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::offsets;

    #[test]
    fn only_the_last_word_of_a_descriptor_changes() {
        let record = |word: u64| [0x4000u64, 0x4000, word].map(u64::to_le_bytes);
        let mut records = [record(0x4000), record(0x4010), record(0x4011)];
        assert!(offsets::<true>(records.as_flattened_mut().as_flattened_mut(), 0x4000, 0x4010));
        assert_eq!(records, [record(0), record(0x10), record(0x4011)]);

        let mut small = [0x4000u32, 0x4000, 0x4008].map(u32::to_le_bytes);
        assert!(offsets::<false>(small.as_flattened_mut(), 0x4000, 0x4010));
        assert_eq!(small, [0x4000u32, 0x4000, 8].map(u32::to_le_bytes));
    }

    #[test]
    fn a_partial_descriptor_is_refused() {
        for size in 1..24 {
            assert!(!offsets::<true>(&mut [0; 24][..size], 1, 2), "{size}");
        }
        assert!(offsets::<true>(&mut [], 1, 2));
        assert!(!offsets::<true>(&mut [0; 32], 1, 2));
    }
}
