use super::{DIGEST_LANES, DigestPartial, digest_seeds};
use std::arch::aarch64::{uint8x16_t, vaeseq_u8, vaesmcq_u8};

#[target_feature(enable = "aes")]
pub(super) fn digest_chunk_aes(ci: usize, chunk: &[u8]) -> DigestPartial {
    let mut states: [uint8x16_t; DIGEST_LANES] = bytemuck::cast(digest_seeds(ci));
    let zero = bytemuck::cast([0u8; 16]);
    // A zero round key makes AESE followed by AESMC and the input
    // XOR equivalent to x86 AESENC, including for the padded final lane.
    let round = |state, key: uint8x16_t| {
        let mixed: u128 = bytemuck::cast(vaesmcq_u8(vaeseq_u8(state, zero)));
        bytemuck::cast(mixed ^ bytemuck::cast::<_, u128>(key))
    };
    let (blocks, remainder) = chunk.as_chunks::<128>();
    for block in blocks {
        let input: [uint8x16_t; DIGEST_LANES] = bytemuck::cast(*block);
        for i in 0..DIGEST_LANES {
            states[i] = round(states[i], input[i]);
        }
    }
    // Return complete blocks directly from registers, before indexing the tail lanes.
    if remainder.is_empty() {
        return bytemuck::cast(states);
    }
    let mut out: DigestPartial = bytemuck::cast(states);
    let (words, tail) = remainder.as_chunks::<16>();
    for (state, word) in out.iter_mut().zip(words) {
        *state = bytemuck::cast(round(bytemuck::cast(*state), bytemuck::cast(*word)));
    }
    if !tail.is_empty() {
        let mut key = [0u8; 16];
        key[..tail.len()].copy_from_slice(tail);
        let lane = &mut out[words.len()];
        *lane = bytemuck::cast(round(bytemuck::cast(*lane), bytemuck::cast(key)));
    }
    out
}

#[test]
fn arm_aes_matches_scalar_for_every_unaligned_tail() {
    if !std::arch::is_aarch64_feature_detected!("aes") {
        return;
    }
    let data: Vec<_> = (0..4112).map(|i| (i * 73 + i / 128 + 19) as u8).collect();
    for start in 0..16 {
        for len in (0..=383).chain([1023, 1024, 1025, 4096]) {
            let chunk = &data[start..start + len];
            let ci = usize::MAX.wrapping_sub(start * 4096 + len);
            // SAFETY: the runtime check above confirmed AES support.
            let aes = unsafe { digest_chunk_aes(ci, chunk) };
            assert_eq!(aes, super::digest_chunk_scalar(ci, chunk), "start={start}, len={len}");
            assert_eq!(aes, super::digest_chunk_partial(ci, chunk));
        }
    }
}
