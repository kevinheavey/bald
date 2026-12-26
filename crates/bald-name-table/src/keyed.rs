//! rustc-hash's hash of a byte string, with secret keys for its constants.
//!
//! The constants are public there. A word equal to one makes a product zero
//! whatever the other factor is, and with that eight bytes of the string.

use std::hash::{BuildHasher, Hasher, RandomState};

static KEYS: bald_par::Once<[u64; 3]> = bald_par::Once::new();

#[cold]
#[inline(never)]
fn draw() -> &'static [u64; 3] {
    KEYS.get_or_init(|| std::array::from_fn(|_| RandomState::new().build_hasher().finish()))
}

/// This process's keys.
#[derive(Clone, Copy)]
pub struct Keys(&'static [u64; 3]);

impl Keys {
    #[inline]
    pub fn get() -> Self {
        Self(KEYS.get().unwrap_or_else(draw))
    }

    /// The hash alone, to mix into another one: a table needs a last step for
    /// its high bits, as `hash_bytes` has.
    #[inline]
    pub fn hash(self, bytes: &[u8]) -> u64 {
        hash(bytes, self.0)
    }
}

#[inline]
fn fold(x: u64, y: u64) -> u64 {
    let full = u128::from(x) * u128::from(y);
    full as u64 ^ (full >> 64) as u64
}

#[inline]
fn word(bytes: &[u8; 8]) -> u64 {
    u64::from_le_bytes(*bytes)
}

/// Three keys, as two words of a string may change places where both products
/// they are in have the same one.
#[inline]
fn hash(bytes: &[u8], &[mut a, mut b, key]: &[u64; 3]) -> u64 {
    let len = bytes.len();
    if len > 16 {
        // All but the last 1 to 16 bytes, which the tail covers.
        let mut bulk = &bytes[..len - 1];
        while let Some((block, rest)) = bulk.split_first_chunk::<16>() {
            let (x, y) = (word(block.first_chunk().unwrap()), word(block.last_chunk().unwrap()));
            (a, b) = (b, fold(a ^ x, key ^ y));
            bulk = rest;
        }
        let tail: &[u8; 16] = bytes.last_chunk().unwrap();
        a ^= word(tail.first_chunk().unwrap());
        b ^= word(tail.last_chunk().unwrap());
    } else if let (Some(first), Some(last)) = (bytes.first_chunk(), bytes.last_chunk()) {
        a ^= word(first);
        b ^= word(last);
    } else if let (Some(first), Some(last)) = (bytes.first_chunk(), bytes.last_chunk()) {
        a ^= u64::from(u32::from_le_bytes(*first));
        b ^= u64::from(u32::from_le_bytes(*last));
    } else if len > 0 {
        a ^= u64::from(bytes[0]);
        b ^= u64::from(bytes[len - 1]) << 8 | u64::from(bytes[len / 2]);
    }
    fold(a, b) ^ len as u64
}

#[cfg(test)]
mod tests {
    use super::{Keys, fold, hash};
    use std::hash::Hasher;

    /// rustc-hash's constants.
    const FX: [u64; 3] = [0x243f_6a88_85a3_08d3, 0x1319_8a2e_0370_7344, 0xa409_3822_299f_31d0];

    fn fx(bytes: &[u8]) -> u64 {
        let mut hash = rustc_hash::FxHasher::default();
        hash.write(bytes);
        hash.finish()
    }

    #[test]
    fn with_public_keys_it_is_rustc_hash() {
        let bytes: Vec<u8> = (0..100u8).map(|i| i.wrapping_mul(37)).collect();
        for len in 0..=bytes.len() {
            let mut hasher = rustc_hash::FxHasher::default();
            hasher.write_u64(hash(&bytes[..len], &FX));
            assert_eq!(hasher.finish(), fx(&bytes[..len]), "length {len}");
        }
    }

    #[test]
    fn strings_with_one_public_hash_get_different_ones() {
        // The fifth word cancels the state that the first two leave, and with
        // it the sixth.
        let state = fold(FX[0] ^ 1, FX[2] ^ 2);
        let state = (0..1000).map(|i| vec![1, 2, 3, 4, state, i, 0, 0, 0, 0]);
        // The second word cancels a constant, and with it the first.
        let constant = (0..1000).map(|i| vec![i, FX[2], 0, 0, 0, 0]);
        // Two words change places.
        let swap = FX[0] ^ FX[2];
        let swapped = [vec![5, 6, 0, 0, 0, 0], vec![6 ^ swap, 5 ^ swap, 0, 0, 0, 0]];
        let names = |words: Vec<Vec<u64>>| -> Vec<Vec<u8>> {
            words.iter().map(|words| words.iter().flat_map(|word| word.to_le_bytes()).collect()).collect()
        };
        for names in [names(state.collect()), names(constant.collect()), names(swapped.into())] {
            assert!(names.iter().all(|name| fx(name) == fx(&names[0])));
            let hashes: std::collections::HashSet<u64> = names.iter().map(|name| Keys::get().hash(name)).collect();
            assert_eq!(hashes.len(), names.len());
        }
    }
}
