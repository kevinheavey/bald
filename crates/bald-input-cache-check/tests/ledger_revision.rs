#![cfg(kani)]

use bald_input_cache_check::{read_revision, revision_bytes};
use std::num::NonZeroU128;

/// The primary cache binds all 128 bits of a required ledger. A single
/// corrupted wire byte cannot turn it into an older or absent ledger.
#[kani::proof]
#[kani::unwind(18)]
fn committed_revision_round_trips_and_rejects_a_corrupt_byte() {
    let revision = NonZeroU128::new(kani::any());
    let mut field = revision_bytes(revision);
    assert_eq!(read_revision(&field), Some(revision));
    let at: usize = kani::any();
    let change: u8 = kani::any();
    kani::assume(at < field.len() && change != 0);
    field[at] ^= change;
    assert_eq!(read_revision(&field), None);
    kani::cover!(revision.is_none() && at == 31, "damaged cold marker rejects the cache");
    kani::cover!(revision.is_some() && at == 0, "damaged required marker rejects the cache");
}
