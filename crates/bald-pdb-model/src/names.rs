//! PDB /names stream serialization.

use crate::{hash_string_v1, push32};
use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use std::num::NonZeroU32;

/// One occupied bucket. Zero denotes a vacant slot, even when the name
/// being hashed is itself empty. Hash the exact bytes written to /names.
#[derive(Clone, Copy)]
pub struct Entry {
    hash: u32,
    offset: NonZeroU32,
}

impl Entry {
    #[inline]
    pub fn new(wire_name: &[u8], offset: NonZeroU32) -> Self {
        Self::hashed(hash_string_v1(wire_name), offset)
    }
    /// The entry of a name whose `hash_string_v1` is `hash`.
    #[inline]
    pub fn hashed(hash: u32, offset: NonZeroU32) -> Self {
        Self { hash, offset }
    }
}

/// Serialize the string buffer and its hash table in the supplied order.
#[inline]
pub fn encode(buffer: &[u8], entries: impl ExactSizeIterator<Item = Entry>) -> Result<Vec<u8>> {
    let count = entries.len();
    let requested = count.checked_mul(2).context("PDB name-bucket count overflows usize")?.max(1);
    let capacity = requested.checked_next_power_of_two().context("PDB name-bucket capacity overflows usize")?;
    let mut buckets = vec![0u32; capacity];
    for Entry { hash, offset } in entries {
        let mut slot =
            usize::try_from(hash).map_err(|e| int_context(e, "PDB name hash exceeds usize"))? & (capacity - 1);
        while buckets[slot] != 0 {
            slot = (slot + 1) & (capacity - 1);
        }
        buckets[slot] = offset.get();
    }

    let mut out = Vec::new();
    push32(&mut out, 0xeffe_effe);
    push32(&mut out, 1);
    push32(&mut out, u32::try_from(buffer.len()).map_err(|e| int_context(e, "PDB name buffer exceeds 4 GiB"))?);
    out.extend_from_slice(buffer);
    push32(&mut out, u32::try_from(capacity).map_err(|e| int_context(e, "PDB name-bucket count exceeds u32"))?);
    for bucket in buckets {
        push32(&mut out, bucket);
    }
    let count = count + 1; // Include the empty string.
    push32(&mut out, u32::try_from(count).map_err(|e| int_context(e, "PDB name count exceeds u32"))?);
    Ok(out)
}
