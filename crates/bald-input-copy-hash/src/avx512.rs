//! XXH3 stripe accumulation, block scrambling and default-secret finalization.

use crate::secret::SECRET;
use bald_binary_read::endian::{ByteOrder, Le};
use std::arch::x86_64::{__m512i, _mm_sfence, _mm512_stream_si512};

type Lanes = [u64; 8];

// Keep the eight independent lanes visible to LLVM inside the AVX-512F kernel.
#[inline(always)]
fn accumulate(acc: Lanes, data: Lanes, secret: Lanes) -> Lanes {
    std::array::from_fn(|i| {
        let keyed = data[i] ^ secret[i];
        let product = (keyed & 0xffff_ffff) * (keyed >> 32);
        // Each adjacent pair contributes its unkeyed words in reverse order.
        acc[i].wrapping_add(data[i ^ 1]).wrapping_add(product)
    })
}

#[inline(always)]
fn scramble(acc: Lanes, secret: Lanes) -> Lanes {
    std::array::from_fn(|i| (acc[i] ^ (acc[i] >> 47) ^ secret[i]).wrapping_mul(0x9e3779b1))
}

const P1: u64 = 0x9e3779b185ebca87;
const P2: u64 = 0xc2b2ae3d27d4eb4f;

#[inline(always)]
fn secret(offset: usize) -> Lanes {
    bytemuck::cast(*SECRET[offset..].first_chunk::<64>().unwrap())
}

// Schedule each complete line on the first hash stripe at or after
// its start. Earlier stripes wrap out of range of the copy slices.
#[inline(always)]
fn copy_line(start: usize, stripe: usize) -> usize {
    stripe.wrapping_sub(start.div_ceil(64))
}

// Keep one 512-bit accumulator across stripes. Carrying an array through
// the loop instead makes LLVM split the arithmetic into two 256-bit halves.
#[inline]
#[target_feature(enable = "avx512f")]
fn stripe(acc: __m512i, data: &[u8; 64], offset: usize) -> __m512i {
    bytemuck::cast(accumulate(bytemuck::cast(acc), bytemuck::cast(*data), secret(offset)))
}

#[target_feature(enable = "avx512f")]
pub(super) fn copy_hash(data: &[u8], body: usize, output: &mut [u8]) -> u128 {
    assert!(data.len() > 240);
    // The suffix leaves a hash stripe for every complete copy line, even
    // when the source and destination have different alignments.
    let source = &data[..data.len() - 64][body..][..output.len()];
    let (head, dst, tail) = bytemuck::pod_align_to_mut::<u8, __m512i>(output);
    let (src_head, rest) = source.split_at(head.len());
    let (src, src_tail) = rest.split_at(size_of_val(dst));
    let start = body + head.len();
    let lines = src.as_chunks::<64>().0;
    let mut store = |stripe| {
        let i = copy_line(start, stripe);
        if let (Some(to), Some(from)) = (dst.get_mut(i), lines.get(i)) {
            // SAFETY: each __m512i is aligned and exclusively borrowed. Each
            // line is written once, with no access before the fence below.
            unsafe { _mm512_stream_si512(to, bytemuck::cast(*from)) };
        }
    };
    let lanes: Lanes =
        [0xc2b2ae3d, P1, P2, 0x165667b19e3779f9, 0x85ebca77c2b2ae63, 0x85ebca77, 0x27d4eb2f165667c5, 0x9e3779b1];
    let mut acc: __m512i = bytemuck::cast(lanes);
    let scramble_secret = secret(128);
    // XXH3 always hashes the last 64 bytes separately, even for a full block.
    let last = data.last_chunk::<64>().unwrap();
    let (stripes, _) = data[..data.len() - 1].as_chunks::<64>();
    let (blocks, rest) = stripes.as_chunks::<16>();
    // There are at most 16 stripes per group, so each secret window
    // (offsets 0..=120) fits. Hash the entire 1 KiB block before streaming
    // its copy lines. Interleaving a store with each hash load can stall
    // when the source and destination have the same page offset.
    for (block, group) in blocks.iter().enumerate() {
        for (i, bytes) in group.iter().enumerate() {
            acc = stripe(acc, bytes, i * 8);
        }
        for i in 0..16 {
            store(block * 16 + i);
        }
        acc = bytemuck::cast(scramble(bytemuck::cast(acc), scramble_secret));
    }
    for (i, bytes) in rest.iter().enumerate() {
        acc = stripe(acc, bytes, i * 8);
        store(blocks.len() * 16 + i);
    }
    let lanes: Lanes = bytemuck::cast(stripe(acc, last, 121));
    _mm_sfence();
    head.copy_from_slice(src_head);
    tail.copy_from_slice(src_tail);
    let low = merge::<11>(&lanes, (data.len() as u64).wrapping_mul(P1));
    let high = merge::<117>(&lanes, !(data.len() as u64).wrapping_mul(P2));
    u128::from(low) | (u128::from(high) << 64)
}

fn merge<const START: usize>(lanes: &[u64; 8], mut sum: u64) -> u64 {
    for i in 0..4 {
        let word = |offset| Le::get_at::<u64>(&SECRET, offset);
        let a = lanes[2 * i] ^ word(START + 16 * i);
        let b = lanes[2 * i + 1] ^ word(START + 16 * i + 8);
        let product = u128::from(a) * u128::from(b);
        sum = sum.wrapping_add(product as u64 ^ (product >> 64) as u64);
    }
    sum ^= sum >> 37;
    sum = sum.wrapping_mul(0x165667919e3779f9);
    sum ^ (sum >> 32)
}

// Exercise the arithmetic even when the runner cannot execute copy_hash.
#[test]
fn lane_arithmetic_matches_wide_reference() {
    let data = std::array::from_fn(|i| P1.wrapping_mul(i as u64 + 1));
    let secret = std::array::from_fn(|i| P2.rotate_right(7 * i as u32));
    let initial = [u64::MAX; 8];
    let accumulated = accumulate(initial, data, secret);
    let scrambled = scramble(accumulated, secret);
    for i in 0..8 {
        let keyed = data[i] ^ secret[i];
        let other = if i % 2 == 0 { i + 1 } else { i - 1 };
        let product = u128::from(keyed as u32) * u128::from(keyed >> 32);
        let sum = (u128::from(initial[i]) + u128::from(data[other]) + product) as u64;
        assert_eq!(accumulated[i], sum);
        let mixed = sum ^ (sum >> 47) ^ secret[i];
        assert_eq!(scrambled[i], (u128::from(mixed) * 0x9e3779b1) as u64);
    }
}
