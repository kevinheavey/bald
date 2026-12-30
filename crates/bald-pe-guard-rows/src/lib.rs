//! The rows of the tables that a load configuration leads to, such as the
//! exception handlers of i386. The loader searches them by halves, so they
//! are in order and none repeats. The proof that none is missing is in
//! `verification/aeneas/GuardRows.lean`.
#![expect(clippy::needless_range_loop, reason = "the Lean proof reads the loops by index")]
use bald_binary_read::endian::{ByteOrder, Le};
use std::num::TryFromIntError;

/// Adds the addresses that entries resolved to.
pub fn add(rows: &mut Vec<u32>, found: &[Option<u64>]) -> Result<(), TryFromIntError> {
    rows.reserve(found.len());
    for index in 0..found.len() {
        if let Some(rva) = found[index] {
            rows.push(u32::try_from(rva)?);
        }
    }
    Ok(())
}

/// Puts the rows in order and leaves one of each. With `count` it returns
/// how often each was there.
pub fn finish(par: &bald_par::Par, rows: &mut Vec<u32>, count: bool) -> Vec<(u32, u32)> {
    par.sort_unstable(rows);
    let counts = if count { repeats(rows) } else { Vec::new() };
    rows.dedup();
    counts
}

/// Each row of a sorted table, and how often it is there.
fn repeats(rows: &[u32]) -> Vec<(u32, u32)> {
    let mut counts: Vec<(u32, u32)> = Vec::with_capacity(rows.len());
    for index in 0..rows.len() {
        let last = counts.len();
        if last != 0 && counts[last - 1].0 == rows[index] {
            counts[last - 1].1 += 1;
        } else {
            counts.push((rows[index], 1));
        }
    }
    counts
}

/// Stores the rows at the start of `bytes`, which has room for them.
pub fn store(bytes: &mut [u8], rows: &[u32]) {
    for index in 0..rows.len() {
        Le::put_at::<u32>(bytes, index * 4, rows[index]);
    }
}
