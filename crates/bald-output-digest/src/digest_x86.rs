//! Process pairs of the existing 128-bit digest lanes with vector AES.

use std::arch::x86_64::{__m256i, _mm256_aesenc_epi128};

use crate::{DigestPartial, digest_seeds, digest_tail};

/// # Safety
/// The CPU must support VAES and AVX2, with OS-enabled YMM register state.
#[target_feature(enable = "vaes,avx2")]
pub(super) unsafe fn digest_chunk_vaes(ci: usize, chunk: &[u8]) -> DigestPartial {
    let mut states: [__m256i; 4] = bytemuck::cast(digest_seeds(ci));
    let (blocks, remainder) = chunk.as_chunks::<128>();
    for block in blocks {
        let input: [__m256i; 4] = bytemuck::cast(*block);
        for i in 0..4 {
            states[i] = _mm256_aesenc_epi128(states[i], input[i]);
        }
    }
    digest_tail(bytemuck::cast(states), chunk, chunk.len() - remainder.len())
}

#[cfg(test)]
mod tests {
    use crate::{DIGEST_CHUNK, digest_chunk_aes, digest_chunk_partial, digest_chunk_scalar};

    #[test]
    fn vector_aes_preserves_lanes_and_unaligned_tails() {
        if !std::arch::is_x86_feature_detected!("vaes")
            || !bald_x86_features::has_avx2()
            || !bald_x86_features::has_aes()
        {
            return;
        }
        let data: Vec<u8> = (0..DIGEST_CHUNK + 160).map(|i| (i as u8).wrapping_mul(37) ^ (i >> 7) as u8).collect();
        for start in [0, 1, 7, 15, 31] {
            for len in (0..=260).chain([1023, 1024, 1025, DIGEST_CHUNK - 1, DIGEST_CHUNK]) {
                let chunk = &data[start..start + len];
                for ci in [0, 1, 47, usize::MAX >> 4] {
                    // SAFETY: all three feature requirements were checked above.
                    let vector = unsafe { super::digest_chunk_vaes(ci, chunk) };
                    let aes = unsafe { digest_chunk_aes(ci, chunk) };
                    assert_eq!(vector, aes, "start={start}, len={len}, ci={ci}");
                    assert_eq!(vector, digest_chunk_partial(ci, chunk));
                    if len <= 260 {
                        assert_eq!(vector, digest_chunk_scalar(ci, chunk));
                    }
                }
            }
        }
    }
}
